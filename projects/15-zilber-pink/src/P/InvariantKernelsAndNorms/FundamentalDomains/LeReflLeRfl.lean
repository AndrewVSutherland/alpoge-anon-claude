import P.InvariantKernelsAndNorms.FundamentalDomains.MatrixSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open PureShimuraBounds PureShimuraBounds.SizeBounds
variable [Sc]
section
variable {S : EncArrTopEncData} {u v : ℕ → ℕ} {a i j : ℕ}
theorem mulIdentitySubring.mulIdentity_5 (x : Bd S (subringInProof_5 a) i) : Bd S (PullBindCondition (↑) fun _ : ℕ => a) i := Bd.algebraMapEqA_4
theorem mulIdentitySubring.primrecEqAdd (x : Bd S (PullBindCondition (↑) u) i) (y : Bd S (PullBindCondition (↑) v) j) : Bd S (PullBindCondition (↑) fun X => u X + v X) (Nat.add 1 (Nat.add i j)) := Bd.instFunNat_3
theorem mulIdentitySubring.pm (x : Bd S (PullBindCondition (↑) u) i) (y : Bd S (PullBindCondition (↑) v) j) : Bd S (PullBindCondition (↑) fun X => u X * v X) (Nat.add 1 (Nat.add i j)) := Bd.instFunNat
theorem mulIdentitySubring.pp (x : Bd S (PullBindCondition (↑) u) i) (y : Bd S (subringInProof_5 a) j) : Bd S (PullBindCondition (↑) fun X => u X ^ a) (Nat.add 1 (Nat.add i j)) := Bd.instFunNat_2
theorem mulIdentitySubring.evalIdentity_4 (x : Bd S (PullBindCondition (↑) u) i) : Bd S (powLePowRightOneLeTwo fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i := Bd.instFun
theorem mulIdentitySubring.natDegreeNeEval_2 (a : ℕ) (h : a ≤ 16 := by decide) : Bd S (subringInProof_5 a) 2 := .evalIdentity_31 (T := subringInProof_5 (16 : ℕ)) (fun _ e => h.trans e) (x := Bd.mvPolynomialOfNat)
end
theorem powBoundInProof_554 (n r d c1 c2 c3Impl ofNatCond : ℕ) : SizeBounds.matrixInProof_7 ((subringInProof_5 n).depGt ((subringInProof_5 r).depGt ((subringInProof_5 d).depGt ((subringInProof_5 c1).depGt ((subringInProof_5 c2).depGt ((subringInProof_5 c3Impl).depGt (subringInProof_5 ofNatCond))))))) 999 subringInProof_5
    fun c : ℕ => ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + ofNatCond) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + ofNatCond) ^ c1) + 1) ^ n) ^ n * W ^ ofNatCond)) ^ (c3Impl * 4) *
      W ^ c3Impl + 1) * r ≤ W ^ c := by
  suffices h : ∀ R, n ≤ R → r ≤ R → d ≤ R → c1 ≤ R → c2 ≤ R → c3Impl ≤ R → ofNatCond ≤ R → ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + ofNatCond) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + ofNatCond) ^ c1) + 1) ^ n) ^ n * W ^ ofNatCond)) ^ (c3Impl * 4) *
      W ^ c3Impl + 1) * r ≤ W ^ ValuationSubringValuationCondition 999 R from
    .subringLinearMap ⟨_, h (n + r + d + c1 + c2 + c3Impl + ofNatCond) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩ fun R s =>
      ⟨_, le_refl (ValuationSubringValuationCondition 999 R), h R s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2⟩
  intro R hn hr hd h1 h2 h3 h4
  have i : Bd (subringInProof_5 R) (PullBindCondition (↑) fun X : ℕ => X) 2 := Bd.instFun_2
  have x : ∀ {m}, m ≤ R → Bd (subringInProof_5 R) (subringInProof_5 m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have E := mulIdentitySubring.primrecEqAdd (mulIdentitySubring.primrecEqAdd (mulIdentitySubring.pm (mulIdentitySubring.pm (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 16)) (mulIdentitySubring.mulIdentity_5 (x h1))) (mulIdentitySubring.pp (mulIdentitySubring.primrecEqAdd i (mulIdentitySubring.pp i (x hd))) (x h2))) (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 2))) (mulIdentitySubring.pm (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 16)) i)
  have q := mulIdentitySubring.pp (mulIdentitySubring.primrecEqAdd (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 1)) (mulIdentitySubring.mulIdentity_5 (x h4))) (x h1)
  have Y := mulIdentitySubring.pm (mulIdentitySubring.pm (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 2)) (mulIdentitySubring.pp (mulIdentitySubring.pp (mulIdentitySubring.primrecEqAdd (mulIdentitySubring.pm (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 2)) (mulIdentitySubring.pm (mulIdentitySubring.primrecEqAdd (mulIdentitySubring.pm (mulIdentitySubring.pm (mulIdentitySubring.pm (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 2)) (mulIdentitySubring.pp (mulIdentitySubring.mulIdentity_5 (x hn)) (mulIdentitySubring.natDegreeNeEval_2 4))) q) E) (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 1))) q))
    (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 1))) (x hn)) (x hn))) (mulIdentitySubring.pp i (x h4))
  exact (mulIdentitySubring.evalIdentity_4 (mulIdentitySubring.pm (mulIdentitySubring.primrecEqAdd (mulIdentitySubring.pm (mulIdentitySubring.pp (mulIdentitySubring.pm (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 4)) Y) (@Bd.mul _ _ _ _ _ _ (x h3) (mulIdentitySubring.natDegreeNeEval_2 4))) (mulIdentitySubring.pp i (x h3))) (mulIdentitySubring.mulIdentity_5 (mulIdentitySubring.natDegreeNeEval_2 1))) (mulIdentitySubring.mulIdentity_5 (x hr)))).le R le_rfl _
    (monotoneInProof_5 (by decide) le_rfl)
end PureShimura.InvariantKernel.M
