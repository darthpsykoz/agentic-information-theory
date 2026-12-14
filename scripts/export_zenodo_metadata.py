#!/usr/bin/env python3
"""Generate Zenodo deposit metadata for the repository (.zenodo.json) and verified papers.

Zenodo gives each verified paper (and repository release) a permanent DOI, automatic
indexing in Google Scholar, OpenAlex, Semantic Scholar, DataCite, and OpenAIRE, and an
archival bundle of PDF + LaTeX + Lean 4 verification context.

Usage:
  python3 scripts/export_zenodo_metadata.py --write-repo-zenodo
  python3 scripts/export_zenodo_metadata.py --out-dir /tmp/zenodo-deposits
"""
import argparse
import html
import json
import pathlib
import re
import sys
import unicodedata

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
SITE_URL = "https://www.gokhanmergen.com/agentic-information-theory/"
REPO_URL = "https://github.com/gokhanmergen/agentic-information-theory"
AUTHOR_NAME = "Mergen, Gökhan"
# Zenodo refuses to register a DOI without a publisher; "Zenodo" is its standard value for self-deposits.
PUBLISHER = "Zenodo"
# The employer disclaimer lives in each paper's Acknowledgment; it is deliberately not repeated in Zenodo metadata.
# Validated manuscripts whose results are neither Lean-verified nor numerically proved
# (a synthesis of known results; a methodology paper). They are not deposited on Zenodo.
NOT_VERIFIED_SLUGS = {"bs-zic-capacity", "catalog-methodology"}


def parse_frontmatter(path: pathlib.Path) -> dict:
    text = path.read_text(encoding="utf-8")
    m = re.match(r"---\n(.*?)\n---", text, re.S)
    meta = {}
    if not m:
        return meta
    for line in m.group(1).splitlines():
        if ":" in line and not line.startswith(" ") and not line.strip().startswith("#"):
            k, v = line.split(":", 1)
            v = v.strip()
            if not v.startswith(('"', "'")):
                v = re.sub(r"\s+#.*$", "", v).strip()
            meta[k.strip()] = v.strip('"').strip("'")
    return meta


def extract_field(tex: str, macro: str) -> str:
    idx = tex.find(f"\\{macro}{{")
    if idx < 0:
        return ""
    start = idx + len(macro) + 1
    depth = 0
    for i in range(start, len(tex)):
        if tex[i] == "{":
            depth += 1
        elif tex[i] == "}":
            depth -= 1
            if depth == 0:
                return " ".join(tex[start + 1:i].split())
    return ""


# LaTeX math -> readable Unicode. Control words are matched with (?![A-Za-z]) rather than \b, because
# \b fails before digits and '_' (e.g. "\le1/3", "\log_2", "\sqrt2" were silently dropped before).
_CW = r"(?![A-Za-z])"
_SYMBOLS = {
    "le": "≤", "leq": "≤", "leqslant": "≤", "ge": "≥", "geq": "≥", "geqslant": "≥", "ne": "≠", "neq": "≠",
    "lt": "<", "gt": ">", "ll": "≪", "gg": "≫", "sim": "~", "approx": "≈", "simeq": "≃", "equiv": "≡",
    "propto": "∝", "times": "×", "cdot": "·", "circ": "∘", "ast": "∗", "star": "⋆", "pm": "±", "mp": "∓",
    "to": "→", "rightarrow": "→", "Rightarrow": "⇒", "leftarrow": "←", "Leftarrow": "⇐",
    "leftrightarrow": "↔", "iff": "⇔", "mapsto": "↦", "infty": "∞", "ell": "ℓ", "partial": "∂",
    "nabla": "∇", "in": "∈", "notin": "∉", "ni": "∋", "subseteq": "⊆", "subset": "⊂", "supseteq": "⊇",
    "supset": "⊃", "cup": "∪", "cap": "∩", "setminus": "∖", "emptyset": "∅", "varnothing": "∅",
    "forall": "∀", "exists": "∃", "neg": "¬", "wedge": "∧", "land": "∧", "vee": "∨", "lor": "∨",
    "otimes": "⊗", "oplus": "⊕", "bigoplus": "⊕", "bigotimes": "⊗", "sum": "∑", "prod": "∏", "int": "∫",
    "ldots": "…", "dots": "…", "cdots": "⋯", "prime": "′", "mid": "|", "vert": "|", "Vert": "‖",
    "langle": "⟨", "rangle": "⟩", "lfloor": "⌊", "rfloor": "⌋", "lceil": "⌈", "rceil": "⌉",
    "perp": "⊥", "top": "⊤", "dagger": "†", "hbar": "ħ", "Re": "Re", "Im": "Im",
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε", "varepsilon": "ε",
    "zeta": "ζ", "eta": "η", "theta": "θ", "vartheta": "ϑ", "iota": "ι", "kappa": "κ", "lambda": "λ",
    "mu": "μ", "nu": "ν", "xi": "ξ", "pi": "π", "rho": "ρ", "varrho": "ϱ", "sigma": "σ", "tau": "τ",
    "upsilon": "υ", "phi": "φ", "varphi": "φ", "chi": "χ", "psi": "ψ", "omega": "ω",
    "Gamma": "Γ", "Delta": "Δ", "Theta": "Θ", "Lambda": "Λ", "Xi": "Ξ", "Pi": "Π", "Sigma": "Σ",
    "Upsilon": "Υ", "Phi": "Φ", "Psi": "Ψ", "Omega": "Ω",
    "odot": "⊙", "bigodot": "⊙", "ominus": "⊖", "oslash": "⊘", "bullet": "•", "diamond": "⋄",
    "boxtimes": "⊠", "boxplus": "⊞", "bigcup": "⋃", "bigcap": "⋂", "coloneqq": "≔", "triangleq": "≜",
    "colon": ":", "lvert": "|", "rvert": "|", "lVert": "‖", "rVert": "‖", "aleph": "ℵ",
    "quad": " ", "qquad": " ",
}
# Relations and set operators are printed with a space on each side, whatever the source spacing.
_SPACED = {"le", "leq", "leqslant", "ge", "geq", "geqslant", "ne", "neq", "lt", "gt", "ll", "gg", "approx",
           "simeq", "equiv", "propto", "to", "rightarrow", "Rightarrow", "leftarrow", "Leftarrow",
           "leftrightarrow", "iff", "mapsto", "in", "notin", "ni", "subseteq", "subset", "supseteq", "supset",
           "cup", "cap", "setminus", "coloneqq", "triangleq", "mid"}
_NAMED_OPS = {"log", "ln", "exp", "min", "max", "sup", "inf", "lim", "limsup", "liminf", "dim", "det", "tr",
              "Pr", "Tr", "rank", "deg", "gcd", "arg", "argmax", "argmin", "sin", "cos", "tanh", "sech", "mmse"}
_DROP = {"left", "right", "bigl", "bigr", "Bigl", "Bigr", "biggl", "biggr", "big", "Big", "bigg", "Bigg",
         "displaystyle", "textstyle", "limits", "nolimits", "middle"}
_SUP = str.maketrans("0123456789+-=()nijkmT*", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱʲᵏᵐᵀ*")
_SUB = str.maketrans("0123456789+-=()ijkmnt", "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ᵢⱼₖₘₙₜ")
_SUP_OK = set("0123456789+-=()nijkmT*")
_SUB_OK = set("0123456789+-=()ijkmnt")
_FONT = r"\\(?:mathbb|mathrm|mathsf|mathcal|mathbf|mathit|mathfrak|boldsymbol|bm|text|textrm|textit|textbf|operatorname|emph)"
# Accents carry meaning (e.g. upper/lower dimensions D̅ vs D̲), so they become combining characters.
_ACCENTS = {"overline": "̅", "bar": "̄", "underline": "̲", "hat": "̂", "widehat": "̂",
            "tilde": "̃", "widetilde": "̃", "vec": "⃗", "dot": "̇", "ddot": "̈",
            "check": "̌"}


def _group(s: str, i: int) -> tuple[str, int]:
    """Argument starting at s[i]: a balanced {...} group, a control word, or one character."""
    if i >= len(s):
        return "", i
    if s[i] == "{":
        depth = 0
        for j in range(i, len(s)):
            depth += (s[j] == "{") - (s[j] == "}")
            if depth == 0:
                return s[i + 1:j], j + 1
        return s[i + 1:], len(s)
    if s[i] == "\\":
        m = re.match(r"\\([A-Za-z]+|.)", s[i:])
        return m.group(0), i + len(m.group(0))
    return s[i], i + 1


def _wrap(x: str) -> str:
    x = x.strip()
    if re.fullmatch(r"\([^()]*\)", x):  # already parenthesized, e.g. Σ^{(X)}
        return x
    # '_' is a word character but must not pass: C^{d_A} has to print as C^(d_A), not C^d_A.
    return x if len(x) <= 1 or re.fullmatch(r"[^\W_][^\W_′.·]*|√?[^\W_]+|\S", x) else f"({x})"


# Literal braces (\{ \}) survive the final brace-stripping pass as private-use placeholders.
_LBRACE, _RBRACE = "", ""


def _plain_math(expr: str) -> str:
    s, out, i = expr, [], 0
    while i < len(s):
        c = s[i]
        if c == "\\":
            m = re.match(r"\\([A-Za-z]+)", s[i:])
            if not m:  # \{ \} \| \, \; etc.
                nxt = s[i + 1:i + 2]
                out.append({"{": _LBRACE, "}": _RBRACE, "|": "‖", ",": " ", ";": " ", ":": " ", "!": "",
                            " ": " "}.get(nxt, nxt))
                i += 2
                continue
            name, i = m.group(1), i + len(m.group(0))
            while i < len(s) and s[i] == " ":  # TeX ignores spaces after a control word
                i += 1
            if name in ("frac", "dfrac", "tfrac"):
                a, i = _group(s, i)
                b, i = _group(s, i)
                den = _plain_math(b).strip()
                # a product in the denominator needs parentheses: \frac{D}{8d} is D/(8d), not D/8d
                den = den if re.fullmatch(r"\d+|\S|\([^()]*\)", den) else f"({den})"
                out.append(f"{_wrap(_plain_math(a))}/{den}")
            elif name in ("binom", "dbinom", "tbinom"):
                a, i = _group(s, i)
                b, i = _group(s, i)
                out.append(f"({_plain_math(a).strip()} choose {_plain_math(b).strip()})")
            elif name == "sqrt":
                if i < len(s) and s[i] == "[":
                    k = s.index("]", i)
                    i = k + 1
                a, i = _group(s, i)
                out.append("√" + _wrap(_plain_math(a)))
            elif re.fullmatch(_FONT, "\\" + name):
                a, i = _group(s, i)
                out.append(_plain_math(a))
            elif name in _ACCENTS:
                a, i = _group(s, i)
                a = _plain_math(a).strip()
                out.append("".join(ch + _ACCENTS[name] for ch in a) if len(a) <= 3 else f"{name}({a})")
            elif name in _DROP:
                pass
            elif name in _SYMBOLS:
                out.append(f" {_SYMBOLS[name]} " if name in _SPACED else _SYMBOLS[name])
            else:  # \log, \max, \Pr, custom macros such as \TV: keep the name, spaced like an operator
                prev = "".join(out).rstrip(" ")
                sep = " " if prev and (prev[-1].isalnum() or prev[-1] in ")]′⁰¹²³⁴⁵⁶⁷⁸⁹⁻ⁿ₀₁₂₃₄₅₆₇₈₉") else ""
                nxt_word = i < len(s) and (s[i].isalnum() or (name in _NAMED_OPS and re.match(r"\\[A-Za-z]", s[i:])))
                out.append(sep + name + (" " if nxt_word else ""))
        elif c in "_^":
            a, i = _group(s, i + 1)
            a = _plain_math(a).strip()
            ok, table = (_SUB_OK, _SUB) if c == "_" else (_SUP_OK, _SUP)
            if a and set(a) <= ok:
                out.append(a.translate(table))
            else:
                out.append(("_" if c == "_" else "^") + _wrap(a))
        elif c in "{}":
            i += 1
        else:
            out.append(c)
            i += 1
    return re.sub(r"[ \t]+", " ", "".join(out))


_TEXT_LETTERS = {"i": "ı", "j": "ȷ", "o": "ø", "O": "Ø", "l": "ł", "L": "Ł", "ss": "ß", "ae": "æ", "AE": "Æ",
                 "oe": "œ", "OE": "Œ", "aa": "å", "AA": "Å"}
_TEXT_ACCENTS = {"'": "\u0301", "`": "\u0300", "^": "\u0302", '"': "\u0308", "~": "\u0303", "=": "\u0304",
                 ".": "\u0307", "u": "\u0306", "v": "\u030c", "H": "\u030b", "c": "\u0327", "k": "\u0328",
                 "r": "\u030a"}


def strip_latex(s: str) -> str:
    # Special letters first (\i in Ar\i{}kan, {\o}, \ss), then accents as combining marks, composed by NFC.
    s = re.sub(r"\\(ss|ae|AE|oe|OE|aa|AA|[ijoOlL])(?![A-Za-z])(?:\{\}|[ \t]+)?", lambda m: _TEXT_LETTERS[m.group(1)], s)
    s = re.sub(r"\{(ı|ȷ|ø|Ø|ł|Ł|ß|æ|Æ|œ|Œ|å|Å)\}", r"\1", s)
    s = re.sub(r"\\([`'^\"~=.]|[uvHckr](?=[\s{]))\s*\{?([A-Za-zıȷ])\}?",
               lambda m: unicodedata.normalize("NFC", m.group(2) + _TEXT_ACCENTS[m.group(1)]), s)
    s = s.replace("\\\\", " ").replace("\\-", "")
    s = re.sub(r"\\(?:emph|textit|textbf|textrm|text|mathrm|texttt)\{([^{}]*)\}", r"\1", s)
    s = s.replace("---", " — ").replace("--", "–").replace("~", " ").replace(r"\ ", " ")
    s = re.sub(r"\\\((.*?)\\\)", lambda m: _plain_math(m.group(1)), s)
    s = re.sub(r"\$([^$]*)\$", lambda m: _plain_math(m.group(1)), s)
    s = s.replace("\\%", "%").replace("\\&", "&").replace("\\_", "_")
    s = re.sub(r"\\[,;:!]", " ", s)
    s = re.sub(r"\\[A-Za-z]+\s*", "", s).replace("{", "").replace("}", "")
    s = s.replace(_LBRACE, "{").replace(_RBRACE, "}")
    return " ".join(s.split())


def repo_zenodo_metadata() -> dict:
    return {
        "title": "Agentic Information Theory: Lean 4 Open Problems, Proofs, and Manuscripts",
        "upload_type": "software",
        "description": (
            "A collaborative agentic research platform for Lean 4 kernel-verified proofs and "
            "disproofs of open problems in information theory. Includes 150+ open problems "
            "paired with frozen Lean 4 + Mathlib statements, machine-checked certificates, "
            "classical textbook theorem libraries, structured research attempts, and standalone "
            "preprints in Agentic Information Theory. "
            "Independent open-access project; not affiliated with IEEE."
        ),
        "creators": [{"name": AUTHOR_NAME}],
        "keywords": [
            "information theory",
            "Lean 4",
            "Mathlib",
            "formal verification",
            "open problems",
            "automated theorem proving",
            "Shannon theory",
            "coding theory",
        ],
        "license": "apache-2.0",
        "access_right": "open",
        "related_identifiers": [
            {"identifier": SITE_URL, "relation": "isSupplementedBy", "scheme": "url"},
            {"identifier": REPO_URL, "relation": "isSupplementTo", "scheme": "url"},
        ],
    }


def paper_zenodo_metadata(d: pathlib.Path) -> dict | None:
    rev = d / "REVIEW.md"
    tex_p = d / "main.tex"
    if not (rev.is_file() and tex_p.is_file()):
        return None
    meta = parse_frontmatter(rev)
    if meta.get("editorial_status") != "t-it-ready":
        return None
    tex = tex_p.read_text(encoding="utf-8")
    title = strip_latex(extract_field(tex, "title")) or d.name
    abs_m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, re.S)
    abstract = strip_latex(abs_m.group(1)) if abs_m else meta.get("verdict_summary", "")
    kw_m = re.search(r"\\begin\{IEEEkeywords\}(.*?)\\end\{IEEEkeywords\}", tex, re.S)
    keywords = [k.strip().rstrip(".") for k in strip_latex(kw_m.group(1)).split(",") if k.strip()] if kw_m else []
    slug = d.name
    dedup_kw = []
    seen_kw = set()
    for kw in keywords + ["information theory", "Lean 4", "formal verification"]:
        if kw.lower() not in seen_kw:
            seen_kw.add(kw.lower())
            dedup_kw.append(kw)
    if slug in NOT_VERIFIED_SLUGS:
        return None
    if not lean_modules(rev.read_text(encoding="utf-8")):
        return None  # only Lean-verified papers are deposited
    kind = "Note Preprint" if meta.get("paper_type") == "note" else "Full-Paper Preprint"
    pub_date = meta.get("verified") or meta.get("accepted") or meta.get("last_reviewed") or "2026-12-05"
    description = "<p>" + html.escape(abstract, quote=False) + "</p>"
    notes = (
        f"Verified {kind} in Agentic Information Theory — Preprints. "
        "Prepared with the assistance of AI research agents under the author's direction; "
        "the main results are validated by Lean 4 proofs or certified numerical computation "
        "and cross-checked by independent agents. No separate human peer review was performed."
    )
    related = [
        (f"{SITE_URL}papers/{slug}.html", "isIdenticalTo", "publication-preprint"),
        (f"{REPO_URL}/tree/main/paper/{slug}", "isSupplementedBy", "software"),
    ]
    creators_legacy, creators_rdm = paper_creators(meta)
    return {
        "slug": slug,
        "zenodo_doi": meta.get("zenodo_doi", ""),
        # Legacy deposition API (/api/deposit/depositions).
        "metadata": {
            "title": title,
            "upload_type": "publication",
            "publication_type": "preprint",
            "publication_date": pub_date,
            "description": description,
            "creators": creators_legacy,
            "keywords": dedup_kw,
            "license": "cc-by-4.0",
            "access_right": "open",
            "publisher": PUBLISHER,
            "notes": notes,
            "related_identifiers": [{"identifier": u, "relation": r, "scheme": "url"} for u, r, _ in related],
        },
        # InvenioRDM records API (/api/records), which the Zenodo web uploader uses.
        "rdm": {
            "access": {"record": "public", "files": "public"},
            "files": {"enabled": True},
            "metadata": {
                "resource_type": {"id": "publication-preprint"},
                "title": title,
                "publication_date": pub_date,
                "publisher": PUBLISHER,
                "creators": creators_rdm,
                "description": description,
                "rights": [{"id": "cc-by-4.0"}],
                "subjects": [{"subject": k} for k in dedup_kw],
                "languages": [{"id": "eng"}],
                "additional_descriptions": [{"description": f"<p>{html.escape(notes, quote=False)}</p>",
                                             "type": {"id": "notes"}}],
                "related_identifiers": [
                    {"identifier": u, "scheme": "url", "relation_type": {"id": r.lower()},
                     "resource_type": {"id": t}} for u, r, t in related
                ],
            },
        },
    }


def human_contributors() -> dict:
    """name -> {affiliation, orcid} from contributors/humans.yml (a flat, hand-maintained YAML list)."""
    path = ROOT / "contributors" / "humans.yml"
    people, cur = {}, None
    if not path.is_file():
        return people
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.lstrip().startswith("#"):
            continue
        m = re.match(r"\s*-?\s*(name|affiliation|orcid):\s*\"?([^\"]*)\"?\s*$", line)
        if line.lstrip().startswith("- "):
            cur = {}
        if m and cur is not None:
            cur[m.group(1)] = m.group(2).strip()
            if "name" in cur:
                people[cur["name"]] = cur
    return people


def paper_creators(meta: dict) -> tuple[list, list]:
    """Creators in paper order from REVIEW.md `authors: ["A B", ...]` (default: the project author),
    with affiliation and ORCID for opted-in human contributors."""
    raw = meta.get("authors", "")
    names = re.findall(r'"([^"]+)"', raw) if raw.startswith("[") else []
    family0, given0 = (x.strip() for x in AUTHOR_NAME.split(",", 1))
    names = names or [f"{given0} {family0}"]
    people = human_contributors()
    legacy, rdm = [], []
    for n in names:
        given, family = n.rsplit(" ", 1)
        info = people.get(n, {})
        c_legacy = {"name": f"{family}, {given}"}
        person = {"type": "personal", "family_name": family, "given_name": given}
        c_rdm = {"person_or_org": person}
        if info.get("orcid"):
            c_legacy["orcid"] = info["orcid"]
            person["identifiers"] = [{"scheme": "orcid", "identifier": info["orcid"]}]
        if info.get("affiliation"):
            c_legacy["affiliation"] = info["affiliation"]
            c_rdm["affiliations"] = [{"name": info["affiliation"]}]
        legacy.append(c_legacy)
        rdm.append(c_rdm)
    return legacy, rdm


def lean_modules(review_text: str) -> list[str]:
    """Lean modules under lean/InfoTheory/{PaperProofs,Solutions}/ cited in REVIEW.md that exist on disk."""
    found = []
    for kind, name in sorted(set(re.findall(r"(?:InfoTheory[./])?(PaperProofs|Solutions)[./]([A-Z][A-Za-z0-9_]*)",
                                            review_text))):
        base = ROOT / "lean" / "InfoTheory" / kind / name
        if base.with_suffix(".lean").is_file() or base.is_dir():
            found.append(f"InfoTheory.{kind}.{name}")
    return found


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-repo-zenodo", action="store_true", help="Write .zenodo.json at repository root")
    ap.add_argument("--out-dir", type=pathlib.Path, help="Export per-paper Zenodo deposit JSON files")
    ap.add_argument("--only", nargs="+", metavar="SLUG", help="Export only these paper slugs")
    ap.add_argument("--pending", action="store_true",
                    help="Skip papers that already have zenodo_doi in REVIEW.md")
    args = ap.parse_args()

    if args.write_repo_zenodo:
        out = ROOT / ".zenodo.json"
        out.write_text(json.dumps(repo_zenodo_metadata(), indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out.relative_to(ROOT)}")

    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)
        count = 0
        for d in sorted(p for p in PAPER_DIR.iterdir() if p.is_dir()):
            if args.only and d.name not in args.only:
                continue
            payload = paper_zenodo_metadata(d)
            if payload and not (args.pending and payload["zenodo_doi"]):
                (args.out_dir / f"{d.name}.zenodo.json").write_text(
                    json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
                )
                count += 1
        print(f"Exported {count} Lean-verified paper Zenodo metadata files to {args.out_dir}")

    if not args.write_repo_zenodo and not args.out_dir:
        ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
