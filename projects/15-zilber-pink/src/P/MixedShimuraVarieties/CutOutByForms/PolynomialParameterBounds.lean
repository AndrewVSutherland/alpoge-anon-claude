import P.MixedShimuraVarieties.CutOutByForms.SmoothHypersurfaces
import P.MixedShimuraVarieties.CutOutByForms.FinSuccEquivSubfield
import P.MixedShimuraVarieties.CutOutByForms.ClosedConditionFormsCondition
import P.MixedShimuraVarieties.JacobiForms.OrderReductionHypotheses
import P.MixedShimuraVarieties.CutOutByForms.ContainsSpecialLinearCharZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl E MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le polynomialIdentity_2 integralBoundEqMin rBound monotoneNatOfLeSuccXBoundLe addIdentity_3)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem botBound (l : submoduleFrame) (𝔥 : Lie (g + r)) : detNeAlgebraMap g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem dimIdentity_3 (l : submoduleFrame) (L : matrixInProof_25 g M) {𝔥 : Lie (g + r)} {T} (a : IntegralIdentityLogCondition 𝔥 T) {W} (h : W ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) :
    differentiableOnGtEval M W + zilberPinkConjectureEqToL M W ≤ minpolyIdentity 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, FinModelModelPData M S ∧ W ⊆ S ∧ zilberPinkConjectureEqToL M S = n}) ⟨_, ⟨𝔥, T, a, botBound l 𝔥, rfl⟩, h, (L.mvPolynomialEqAeval_2 r 𝔥 T a).2.1⟩
  simp only [F.defect, sub_add_cancel]
  exact_mod_cast this
theorem dimBound_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (L : matrixInProof_25 g M) {W : Set (Pt (g + r))} (s : W ⊆ detEqUniv g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ differentiableOnGtEval M W + zilberPinkConjectureEqToL M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.extInProof_3 g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, FinModelModelPData M S ∧ W ⊆ S ∧ zilberPinkConjectureEqToL M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, botBound l 𝔭, rfl⟩, fun y hy => xMembership _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := existsDerivation G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (traceDivisibility G l (baseVarInProof_2 l hγ) c).2.2 y hy.1
  have m := minpolyIdentityBound ((t1 (a.submoduleSubmoduleIff.1 hy)).subDepLeU l) (arithmeticActionImpl γ.1 y)
  rw [t2, a.minpolyIdentityIdentity l (a.submoduleSubmoduleIff.1 hy), ← (L.mvPolynomialEqAeval_2 r 𝔥 T a).2.1, e] at m
  simp only [F.defect, sub_add_cancel]
  exact_mod_cast m
theorem evalEqUniv (l : submoduleFrame) (L : matrixInProof_25 g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : SubSubmoduleCondition 𝔩 τ₀) {V} (h : V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 τ₀))
    (hq : q ∈ submoduleSubmodule 𝔩 τ₀) : differentiableOnGtEval M V + zilberPinkConjectureEqToL M V + minpolyIdentity (𝔩 ⊓ subDep q) q ≤ minpolyIdentity 𝔩 τ₀ + sd q := by
  obtain ⟨x1, x2Impl, powBoundInProof_2⟩ := (l.extInProof_12 g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.extInProof_3 g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.extInProof_12 g r 𝔩 q x1).2.2.2.1 _ (a.inlEqMvPolynomial l)).2.2.2.2 ((((l.extInProof_3 g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := dimIdentity_3 l L (a.up le_sup_right s1.2.1) (h.trans (lieSubset _ (x2Impl.ge.trans (submoduleSubmoduleInclusion le_sup_left q))))
  unfold sd
  omega
theorem algebraicNumbersLeW (k : ConjData) {w Z : ℕ} {x : Pt (g + r)} (h : x ∈ subringDepGt g r M w Z) (x0 : co M x ≠ 0) : finrankLeMinpoly F.AlgebraicNumbersImpl (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.AlgebraicNumbersImpl _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, pairIdentity, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine pairIdentity (map_injective (algebraMap ℤ F.AlgebraicNumbersImpl) (algebraMap ℤ F.AlgebraicNumbersImpl).injective_int
    ((MixedSiegelBounds.A.pNeTotalDegree hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← polynomialEqEval_3, mvPolynomialIdentity_2 (f1.map _), polynomialEqEval_3, f2, mul_zero]
theorem aevalEqZero_3 (G : DomIntegralIdentityFinFaceData) (k : ConjData) (b : MvPolynomialSubringCondition_2) (L : matrixInProof_25 g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 (co M) F.AlgebraicNumbersImpl) (subringDepGt g r M w Z)) {x} (h : x ∈ subringDepGt g r M w Z) :
    ∃ W, NcardUnivCondition M (subringDepGt g r M w Z) W ∧ x ∈ W ∧ differentiableOnGtEval M W + zilberPinkConjectureEqToL M W + finrankLeMinpoly K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, finsuppAntidiagIffDegree⟩, -⟩ := b.conjInProof_5 g r M _ _ L.good
  have no := (G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := L.gen r K inferInstance x h.1
  have subgroupInProof_2 := continuousLinearMapInProof (prodIdentity_3 M K x) (aMemDetLog _ _ h.1) subset_rfl
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := existsBddAboveDim (subMembershipSubalgebra := FinModelModelPData M) (⟨Nat.sSup_mem ⟨0, OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.monotoneInclusion (OptimalSubvarieties.JacobiForms.computableGtSub g1.1)
    (OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.zeroMembership g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.chains (detEqUniv g r) (F.isHomogeneousIdentity (co M)) (detEqUniv g r)) _)
    g1 (detLogIdentity (closedInProof (algebraicClosureLeMvPolynomial K) c) h)
  have submoduleInProof_20 : differentiableOnGtEval M W ≤ differentiableOnGtEval M (prodIdentity_3 M K x) := submoduleExpSym
  obtain ⟨y, y1Impl, y2⟩ := (G.f.binaryPolynomial _ _ _ _ _ finsuppAntidiagIffDegree).1 W F.AlgebraicNumbersImpl w1Impl.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have hRLeY : zilberPinkConjectureEqToL M W ≤ zilberPinkConjectureEqToL M (prodIdentity_3 M F.AlgebraicNumbersImpl y) := (G.f.submoduleMatrix_13 _ _ _ no).2.2.2.1 _ _ y2
  have maxInProof := (L.gen r F.AlgebraicNumbersImpl inferInstance y (w1Impl.2.1 y1Impl).1).2.1
  have ofRealInv := algebraicNumbersLeW k (w1Impl.2.1 y1Impl) (finsuppAntidiagIffDegree.ne _ (w1Impl.2.1 y1Impl).1)
  exact ⟨W, w1Impl, w2Impl (aMemDetLog _ _ h.1), by omega⟩
def isUnitEqMul {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem lastCasesInlGt {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : divisorsImageImage D Φ) :
    (∀ u, divisorsImageImage D fun y => Φ (isUnitEqMul y u)) ∧ ∀ y, divisorsImageImage D fun u => Φ (isUnitEqMul y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.intermediateFieldGt fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [isUnitEqMul]
  · convert h.intermediateFieldGt fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [isUnitEqMul]
theorem castSuccEqY {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : isUnitEqMul (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [isUnitEqMul]
theorem divisorsImageImage.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : divisorsImageImage d f) (l : d ≤ d') : divisorsImageImage d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem InlInrCondition_4.mono {R R' : ℕ} (h : InlInrCondition_4 g r M R) (l : R ≤ R') : InlInrCondition_4 g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem hAuxBnd {R μ j v n e M : ℕ} (b : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (h6Impl : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨integralBoundEqMin b (Le.mul Le.ackBound (Le.pow (Le.subInProof_2 h6Impl) Le.ackBound)), integralBoundEqMin b (Le.add (Le.add (Le.add (Le.subInProof_2 h1)
    (Le.mul (Le.subInProof_2 h2) (Le.subInProof_2 h3))) Le.ackBound) (Le.mul (Le.subInProof_2 h2) (Le.subInProof_2 h4))),
    integralBoundEqMin b (Le.pow (Le.add (Le.subInProof_2 h5) Le.ackBound) (Le.add (Le.subInProof_2 h3) Le.ackBound)),
    integralBoundEqMin b (Le.add Le.ackBound (Le.mul (Le.add (Le.subInProof_2 h3) Le.ackBound) (Le.subInProof_2 h5))), integralBoundEqMin b (Le.add Le.ackBound (Le.subInProof_2 h2))⟩
theorem powBoundInProof_14 {R n : ℕ} (b : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (h : n ≤ R) : (R + 2) ^ MixedSiegelBounds.A.kkImpl n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨integralBoundEqMin b (Le.pow (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.mul (Le.pow Le.ackBound (Le.mul (Le.add (Le.subInProof_2 h) Le.ackBound)
    (Le.add (Le.subInProof_2 h) Le.ackBound))) (Le.pow (Le.add (Le.subInProof_2 h) Le.ackBound) Le.ackBound))), integralBoundEqMin b (Le.add (Le.subInProof_2 le_rfl) Le.ackBound),
    integralBoundEqMin b (Le.pow (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.subInProof_2 h))⟩
theorem mulIdentityNatAbs_2 {R j v n : ℕ} (b : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨integralBoundEqMin b (Le.add (Le.add (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 le_rfl)) (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 le_rfl)))
    (Le.mul (Le.subInProof_2 h2) (Le.subInProof_2 h3))), integralBoundEqMin b (Le.add (Le.mul (Le.subInProof_2 h2) (Le.subInProof_2 h4)) Le.ackBound),
    integralBoundEqMin b (Le.mul (Le.add (Le.subInProof_2 h2) Le.ackBound) (Le.subInProof_2 le_rfl))⟩
theorem boundRange {Z R c n e : ℕ} (b : SiegelOptimalBounds.ContainsSpecialLinearImpl Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  integralBoundEqMin b (Le.add (Le.mul Le.ackBound (Le.add (Le.mul (Le.subInProof_2 h3) (Le.subInProof_2 h4)) (Le.mul (Le.subInProof_2 h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.ackBound (Le.subInProof_2 le_rfl)) (Le.pow Le.ackBound (Le.subInProof_2 le_rfl))) Le.ackBound)
    (Le.pow (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.subInProof_2 h1))) (Le.subInProof_2 le_rfl))))) Le.ackBound)
end OptimalSubvarieties.matrixInProof_45
