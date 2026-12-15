import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalLayerEntropyBox
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoMessageSignal

/-! Uniform finite-code bounds for the actual smoothed input layers. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

def codeUniformMessageLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n) (i : Fin K) :
    Measure (Fin (code.messages i)) := Measure.uniformOfFinset Finset.univ

instance codeUniformMessageLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n) (i : Fin K) :
    IsProbabilityMeasure (codeUniformMessageLaw code i) := by
  letI : Nonempty (Fin (code.messages i)) := ⟨⟨0,code.messages_pos i⟩⟩
  unfold codeUniformMessageLaw
  infer_instance

def physicalCodeLayerEntropy {K M N n L : ℕ} {u : ℕ → ℕ}
    (code : ConstantMimoCode K M N n) (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ)
    (v : ℝ≥0) (i : Fin K) (t : Fin L) : ℝ :=
  triangularInputLayerEntropy (fun a => u a*2)
    (smoothedLayerLaw (fun a => u a*2) (physicalCleanLayerLaw (Ψ i)
      (codeInputLaw code i (codeUniformMessageLaw code i))) v) t

/-- A finite-code input layer satisfies both entropy boxes with constants
independent of code, blocklength and power. -/
theorem physical_code_layer_entropy_bounds {K M N n L : ℕ} {u : ℕ → ℕ}
    (code : ConstantMimoCode K M N n) (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ)
    (v : ℝ≥0) (hv : v ≠ 0) (power : ℝ) (hp : 1 ≤ power)
    (hpow : code.RespectsPower power) (i : Fin K) (t : Fin L) :
    -(n : ℝ)*layerEntropyLowerConstant (u t.val*2) v ≤ physicalCodeLayerEntropy code Ψ v i t ∧
    physicalCodeLayerEntropy code Ψ v i t ≤
      (n : ℝ) * ((u t.val : ℝ)*Real.log power + physicalLayerUpperConstant (Ψ i) v t) := by
  let ν := codeInputLaw code i (codeUniformMessageLaw code i)
  haveI : IsProbabilityMeasure ν := inferInstance
  have hm : ∀ a b, Integrable (fun x => ‖x a b‖^2) ν :=
    codeInputLaw_coordinate_integrable code i _
  have he := codeInputLaw_energy_le code i (codeUniformMessageLaw code i) hpow
  constructor
  · exact physical_input_layer_entropy_lower (Ψ i) ν v hv hm t
  · exact physical_input_layer_entropy_upper (Ψ i) ν v hv power hp hm he t

open Lean in
run_cmd do
  for decl in #[``codeUniformMessageLaw_probability, ``physical_code_layer_entropy_bounds] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
