import P.AbcPolynomialMethod.WittTaylorShifts.ArithmeticConditionCondition
import P.AbcPolynomialMethod.WittTaylorShifts.TruncateWittVector

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.EffectiveForm
open NumberFieldAbc.GrowthSteps.PrimeCharPCondition_9

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def mvPolynomialElimInr_7 (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (v : elimInr fun _ : ι => m + 1) : MvPolynomial (elimInr fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (coeffInProof_4 (m := m) x v)
  else mvPolynomialElimInr_3 T x (expInProof_29 (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem evalEqAdd_2 (T : Finset ι) (x : Pt p ι Ω) (q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K
    (m + 1) ι) :
    eval (coeffInProof_4 x) (mvPolynomialElimInr_3 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialElimInr_3, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [mvPolynomialElimInr_3, ev, aeval_X]
    split_ifs <;> simp [coeffInProof_4]

omit [Fact p.Prime] in
private theorem aevalX_3 (T : Finset ι) (x : Pt p ι Ω) (u : elimInr fun _ : ι => m + 1) :
    mvPolynomialElimInr_3 (K := K) T x (X u) = if u.1.1 ∈ T then C (coeffInProof_4 x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem pderivEqZero_9 (T : Finset ι) (x : Pt p ι Ω)
    (q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) {w : elimInr fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (mvPolynomialElimInr_3 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, aevalX_3]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem pderivIdentity_11 (T : Finset ι) (x : Pt p ι Ω)
    (q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) {w : elimInr fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (mvPolynomialElimInr_3 T x q) = mvPolynomialElimInr_3 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, aevalX_3]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem coeffIdentity_44 {S : Type} [CommRing S] [Algebra K S] {y y' : Pt p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (SharpInequalityReduction.mvPolynomialWittVector p K y F).coeff j = (SharpInequalityReduction.mvPolynomialWittVector p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (SharpInequalityReduction.mvPolynomialWittVector p K y F) =
      WittVector.truncate (j + 1) (SharpInequalityReduction.mvPolynomialWittVector p K y' F) := by
    simp only [SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem pderivExp (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : elimInr fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (expInProof_29 (m := m) ρ i j) = 0 := by
  classical
  set ψ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι →ₐ[K] SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (expInProof_29 (m := m) ρ i j) = expInProof_29 (m := m) ρ i j := by
    have e1 : ψ (expInProof_29 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p
        (fun _ : ι => m + 1) K) (ρ i)) =
        SharpInequalityReduction.mvPolynomialWittVector p K
            (fun l => WittVector.map ψ.toRingHom (aevalIdentity p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, expInProof_29]
    refine coeffIdentity_44 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [aevalIdentity, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : elimInr (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem matrixNeZero_31 [CharP K p] [Fintype ι] [Fintype (elimInr fun _ : ι => m + 1)]
    [DecidableEq (elimInr fun _ : ι => m + 1)] (wittVector_118 : PrimeCharPCondition_39)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : Pt p ι Ω)
    (hEt : AevalPderivCondition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : elimInr (fun _ : ι => m + 1) =>
      eval (coeffInProof_4 x) (pderiv w (mvPolynomialElimInr_7 T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (elimInr fun _ : ι => m + 1) =>
    eval (coeffInProof_4 x) (pderiv w (mvPolynomialElimInr_7 T ρ x v)) with hM
  have pderivInProof_11 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (elimInr fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w hvImpl
    simp [hM, mvPolynomialElimInr_7, hvImpl, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (elimInr fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (expInProof_29 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w hvImpl
    simp only [hM, Matrix.of_apply, mvPolynomialElimInr_7, ite_eq_right hvImpl]
    split_ifs with hw
    · rw [pderivEqZero_9 T x _ hw, map_zero]
    · rw [pderivIdentity_11 T x _ hw, evalEqAdd_2]
  let b : (elimInr fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have hlev : ∀ v : (elimInr fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases hvImpl : v.1.1 ∈ T
    · rw [hT v w hvImpl, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w hvImpl]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right hvImpl, ite_eq_right hw] at hvw
          have := hlev v; have := hlev w
          omega
        rw [pderivExp ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let matrixFderiv : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have reflInProof_10 : matrixFderiv.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := hEt.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, matrixFderiv, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v hvImpl
    have h1 := hlev v
    have h2 := hlev v₀
    simp only [b] at hvImpl
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at hvImpl ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have hvImpl : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (hvImpl v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (hvImpl v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (matrixFderiv.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (hvImpl v).1, ite_eq_right (hvImpl w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (hvImpl ⟨_, hvb⟩).2
      obtain rfl : j' = L := (hvImpl ⟨_, hwb⟩).2
      exact wittVector_118 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show matrixFderiv.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix matrixFderiv from rfl,
      ← RingHom.map_det]
    exact fun h => reflInProof_10 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem existsMvPolynomialSupported [CharP K p] [Fintype ι] (wittVector_118 : PrimeCharPCondition_39)
    (wittVector_117 : PrimeInjectiveCondition_2) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (hEqImpl : ∀ i ∉ T, SharpInequalityReduction.CoeffCondition_7 (m + 1) (SharpInequalityReduction.mvPolynomialWittVector p K x (ρ i)) 0)
    (hEt : AevalPderivCondition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := elimInr fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := mulMemIdeal (mvPolynomialElimInr_7 (m := m) T ρ x) (coeffInProof_4 x)
    (fun v => by
      unfold mvPolynomialElimInr_7
      split_ifs with h
      · simp
      · rw [evalEqAdd_2, expInProof_29, aevalIdentityEqCoeff x (ρ v.1.1) v.2]
        simpa using hEqImpl v.1.1 h v.1.2 v.2)
    (matrixNeZero_31 wittVector_118 T ρ x hEt)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (coeffInProof_4 (m := m) x v) else X v
  have hWittVector_2 : ∀ q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι, σ (mvPolynomialElimInr_3 T x q) =
      mvPolynomialElimInr_3 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvPolynomialElimInr_3, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [mvPolynomialElimInr_3, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have hEvalIdentity_18 : ∀ q, eval (coeffInProof_4 x) (σ q) = eval (coeffInProof_4 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine wittVector_117 p m K Ω ι T x hInj G f (σ s₀) (by rwa [hEvalIdentity_18]) ?_
  have h1 := hmul (mvPolynomialElimInr_3 T x f) (by rw [evalEqAdd_2, hf])
  have h2 : σ (s₀ * mvPolynomialElimInr_3 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (mvPolynomialElimInr_7 (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, hWittVector_2, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold mvPolynomialElimInr_7
  split_ifs with h
  · simp [σ, h]
  · rw [hWittVector_2]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem charPCharPOfInjectiveAlgebraMap_2 : ArithmeticConditionCondition_9 := by
  intro wittVector_118 wittVector_117 ihxInProof_2 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J hEqImpl hEt hInj hSubmoduleCompletionWitt t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with hLamBound_4
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, SharpInequalityReduction.CoeffCondition_7 (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', SharpInequalityReduction.mvPolynomialWittVector, MvPolynomial.eval_map] using hEqImpl i hi
  have h2 : AevalPderivCondition T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v hvImpl hkerImpl => hEt.2 v hvImpl fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact hEt.1 i hi
    · have := hkerImpl i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, SharpInequalityReduction.mvPolynomialWittVector] using hSubmoduleCompletionWitt i hi k
  obtain ⟨x', hgateInProof, hAb⟩ := ihxInProof_2 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', hgateInProof, fun f hf => ?_⟩
  obtain ⟨s, hs, hsfImpl⟩ := existsMvPolynomialSupported wittVector_118 wittVector_117 T ρ x hEqImpl hEt hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (idealInProof_11 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change HermiteCondition p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [aevalIdentityEqCoeff x' (ρ i) hj]
    have := hAb i hi j (by omega)
    convert this using 2
    simp only [ρ', SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : HermiteCondition p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle hsfImpl
  rw [map_mul] at hmem
  refine HermiteCondition.aInProof ?_ hmem
  rw [constantCoeffEqAdd_2 hgateInProof]
  exact hs

end ExplicitBounds.NumberFieldAbc.GrowthSteps
