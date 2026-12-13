Round-2 referee validation scripts (independent of the drafter's code; floating point unless stated).
ident.py           exact rational check of Lemma 5 identities, the App. B end-point value and Thm 2 algebra -> ident.out
e2e.py             library: DCA solver for the Gaussian program, KKT multipliers by SDP, paper's certificate
                   construction (Lemma 6 -> Lemma 3), and an independent conic solve of the Wang-Chen program Psi_Z
run_vs3.py SEED N  D3-targeted vector-scalar instances (d1 in {2,3,4}, d2=1): certificate margin and f(B)-Psi_Z
                   (run: python3 run_vs3.py 7 14; all 14 certified, |f(B)-Psi_Z| <= 8.3e-6)
run_r1.py SEED N   rank-one Sigma_12, D2 < Cov(X2|X1): explicit Thm-2 certificate (run: python3 run_r1.py 3 10;
                   all certified, min margin 3.7e-5; Psi_Z solves ill-conditioned, |gap| <= 4e-3)
adv_dist.py        3000 Nelder-Mead adversarial trials of dist(2C,V) - delta(sigma): max 0.0
rem6.py            Remark 6 sketched rank-one sufficiency: 0 failures/1500 (min slack 1e-3 at norm 0.999);
                   full-rank 2x2 C: 32/300 failures
rw_positioning.py  Example 1 vs Rahman-Wagner Sec. 6 -> rw_positioning.out
