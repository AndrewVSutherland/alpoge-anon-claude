import P.TranscendenceValuations.ProjectiveLineMaps.HcoordEach

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.M
open Polynomial

section SubgroupCoreConditionCondition
variable {E : Type} [Field E]

def natDegreeIdentity (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem isHomogeneousInProof_29 (de : ℕ) (a : Fin (de + 1) → E) : (natDegreeIdentity de a).IsHomogeneous de := by
  unfold natDegreeIdentity
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem aevalEqPow {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (natDegreeIdentity de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [natDegreeIdentity, map_sum, mul_assoc]

theorem mvPolynomialEqSum_3 (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (natDegreeIdentity de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [natDegreeIdentity, map_sum, mul_assoc]

theorem lamEqAlgebraMap {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (natDegreeIdentity de a) = natDegreeIdentity de (fun k => s (a k)) := by
  simp [natDegreeIdentity, map_sum]

theorem mulEqMvPolynomial (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    natDegreeIdentity de (fun k => μ * a k) = MvPolynomial.C μ * natDegreeIdentity de a := by
  simp only [natDegreeIdentity, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem supportIdentity_33 (m0 : mvPolynomialInProof_2.modelInProof_2) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : ProjectiveLineEndomorphism K de) (i : Fin 2) :
    ![g.F, g.G] i = natDegreeIdentity de (fun k => formCoeffs de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.arithmeticActionImpl v i := by fin_cases i <;> rfl
  rw [e1, hact v i, mvPolynomialEqSum_3]

def mNePolynomial (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem coeffIdentity_183 (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (mNePolynomial de a).coeff k = a k := by
  simp [mNePolynomial, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem natDegreeLeDe_2 (de : ℕ) (a : Fin (de + 1) → E) : (mNePolynomial de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem evalEqRange (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (mNePolynomial de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [mNePolynomial, eval_finsetSum]

theorem natDegreeIdentity_9 (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = mNePolynomial de (fun k => p.coeff k) := by
  ext n
  simp only [mNePolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def SubMatrixRelEqCases (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem sumEqLast_2 (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem sumEqEval_2 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (mNePolynomial de a).eval x := by
  simp [evalEqRange]

theorem mvPolynomialGtBit (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra hNeInProof
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr hNeInProof
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem pEqMul (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end SubgroupCoreConditionCondition

theorem mulIdentity_826 {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : mvPolynomialInProof_2.abelianVarietyGrpProper w = z) :
    w 0 * homogeneousCoords z 1 = w 1 * homogeneousCoords z 0 := by
  unfold mvPolynomialInProof_2.abelianVarietyGrpProper at h
  split_ifs at h with h1
  · subst h
    simp [homogeneousCoords, h1]
  · subst h
    simp only [homogeneousCoords, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem finCasesGt_4 {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    homogeneousCoords (x.map s) = fun i => s (homogeneousCoords x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [homogeneousCoords]

theorem sizeNeZero {A : Type} [Field A] (x : Option A) : homogeneousCoords x ≠ 0 := by
  cases x with
  | none => intro h; simpa [homogeneousCoords] using congrFun h 0
  | some a => intro h; simpa [homogeneousCoords] using congrFun h 1

theorem cEqSupport (m0 : mvPolynomialInProof_2.modelInProof_2) {K ι : Type} [Field K] {de : ℕ} (g : ProjectiveLineEndomorphism K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (eisensteinSeriesUpperHalfPlane : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, eisensteinSeriesUpperHalfPlane x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, SubMatrixRelEqCases de (formCoeffs de ![g.F, g.G]) (homogeneousCoords (p x)) (eisensteinSeriesUpperHalfPlane x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, SubMatrixRelEqCases de c (homogeneousCoords (p x)) (eisensteinSeriesUpperHalfPlane x)) :
    ∃ μ : K, c = μ • formCoeffs de ![g.F, g.G] := by
  classical
  obtain ⟨hNatDegreeLeN, hNatDegreeLeN_2, hcop, htop, hcoefImpl, -⟩ := m0 K de g
  set comapIffValuation := formCoeffs de ![g.F, g.G] with hcvImpl
  set P := mvPolynomialInProof_2.existsDifferentiableOnMetric g.F
  set Q := mvPolynomialInProof_2.existsDifferentiableOnMetric g.G
  have hP : P = mNePolynomial de (fun k => comapIffValuation (0, k)) := by
    rw [natDegreeIdentity_9 de P hNatDegreeLeN]; congr 1; funext k; exact (hcoefImpl k).1.symm
  have hQ : Q = mNePolynomial de (fun k => comapIffValuation (1, k)) := by
    rw [natDegreeIdentity_9 de Q hNatDegreeLeN_2]; congr 1; funext k; exact (hcoefImpl k).2.symm
  set pc := mNePolynomial de (fun k => c (0, k))
  set qc := mNePolynomial de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have hDegreeLeMul : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := natDegreeLeDe_2 de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := natDegreeLeDe_2 de _
      exact natDegree_mul_le.trans (by omega)
  set SubmoduleMatrixCondition : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ SubmoduleMatrixCondition, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold SubMatrixRelEqCases at h1 h2
    rw [hpx] at h1 h2
    simp only [homogeneousCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [sumEqEval_2, sumEqEval_2] at h1 h2
    rw [← hP, ← hQ] at h2
    have := mvPolynomialGtBit _ _ _ _ (eisensteinSeriesUpperHalfPlane x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have toExtInProof_20 : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold SubMatrixRelEqCases at h1 h2
      rw [hpx] at h1 h2
      simp only [homogeneousCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [sumEqLast_2, sumEqLast_2] at h1 h2
      have hx' := mvPolynomialGtBit _ _ _ _ (eisensteinSeriesUpperHalfPlane x) (hy0 x hx) h1 h2
      have hInrIdentity_30 : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (natDegreeLeDe_2 de _) (by rw [hQ]; exact natDegreeLeDe_2 de _),
          coeff_mul_add_eq_of_natDegree_le (natDegreeLeDe_2 de _) (by rw [hP]; exact natDegreeLeDe_2 de _)]
        have e0 := coeffIdentity_183 de (fun k => c (0, k)) (Fin.last de)
        have e1 := coeffIdentity_183 de (fun k => c (1, k)) (Fin.last de)
        have e2 := coeffIdentity_183 de (fun k => comapIffValuation (0, k)) (Fin.last de)
        have e3Impl := coeffIdentity_183 de (fun k => comapIffValuation (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 e3Impl
        rw [hP, hQ, e0, e1, e2, e3Impl, hx']
        ring
      have hcard : 2 * de ≤ SubmoduleMatrixCondition.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra hR0Impl
      have hNeInProof : R.natDegree ≠ 2 * de := fun h =>
        hR0Impl (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact hInrIdentity_30))
      exact hR0Impl (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R SubmoduleMatrixCondition hroots (by omega))
    · have hcard : T.card = SubmoduleMatrixCondition.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R SubmoduleMatrixCondition hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp toExtInProof_20
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have hSumMemRange : P.natDegree = de := le_antisymm hNatDegreeLeN (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact pEqMul P Q pc qc hcop hP0 (by rw [hSumMemRange]; exact natDegreeLeDe_2 de _) heq
    · have hNatDegreeEqLeAntisymm : Q.natDegree = de := le_antisymm hNatDegreeLeN_2 (le_natDegree_of_ne_zero h)
      have hAevalGtElim : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := pEqMul Q P qc pc hcop.symm hAevalGtElim (by rw [hNatDegreeEqLeAntisymm]; exact natDegreeLeDe_2 de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext ikImpl
  obtain ⟨i, k⟩ := ikImpl
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [coeffIdentity_183, hP, coeffIdentity_183] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [coeffIdentity_183, hQ, coeffIdentity_183] at this
    simpa using this

theorem mvPolynomialInProof_598 (m0 : mvPolynomialInProof_2.modelInProof_2) : mvPolynomialInProof_2.NumberFieldCardCondition_20 := by
  intro K' K _ _ _ _ s de g T hT hmapImpl
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, hcoefImpl, hact, -, -, -⟩ := m0 K de g
  set comapIffValuation := formCoeffs de ![g.F, g.G] with hcvImpl
  have hMvPolynomialIdentity_32 : ∀ x : Option K', ∃ y : Option K', x ∈ T → mvPolynomialInProof_2.evalDistinct g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := hmapImpl x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using hMvPolynomialIdentity_32
  have hSizeEqBy_3 : ∀ x ∈ T, SubMatrixRelEqCases de comapIffValuation (homogeneousCoords (x.map s)) (fun i => s (homogeneousCoords (y x) i)) := by
    intro x hx
    have h1 := mulIdentity_826 (g.arithmeticActionImpl (homogeneousCoords (x.map s))) _ (hy x hx)
    rw [finCasesGt_4 s (y x)] at h1
    unfold SubMatrixRelEqCases
    rw [← hact (homogeneousCoords (x.map s)) 0, ← hact (homogeneousCoords (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, comapIffValuation (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(hcoefImpl (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(hcoefImpl (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (comapIffValuation (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have key2Impl : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), comapIffValuation (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (comapIffValuation (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have hSizeEqBy_8 : ∀ x ∈ T, SubMatrixRelEqCases de (fun ikImpl => φ (comapIffValuation ikImpl)) (homogeneousCoords x) (homogeneousCoords (y x)) := by
    intro x hx
    have h := congrArg φ (hSizeEqBy_3 x hx)
    unfold SubMatrixRelEqCases at h ⊢
    rw [finCasesGt_4] at h
    rw [key2Impl, key2Impl] at h
    exact h
  have constantZeroNumberField : ∀ x ∈ T, SubMatrixRelEqCases de (fun ikImpl => s (φ (comapIffValuation ikImpl))) (homogeneousCoords (x.map s))
      (fun i => s (homogeneousCoords (y x) i)) := by
    intro x hx
    have h := congrArg s (hSizeEqBy_8 x hx)
    unfold SubMatrixRelEqCases at h ⊢
    rw [finCasesGt_4]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (homogeneousCoords (y x) i)) ≠ 0 := by
    intro x _
    rw [← finCasesGt_4]
    exact sizeNeZero _
  obtain ⟨μ, hExpIdentity_29⟩ := cEqSupport m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (homogeneousCoords (y x) i)) hy0 (by omega) hSizeEqBy_3 _ constantZeroNumberField
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun hExpIdentity_29 (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (comapIffValuation (i, k)))) = fun k => μ * comapIffValuation (i, k) := fun i =>
    funext fun k => by simpa using congrFun hExpIdentity_29 (i, k)
  have hF : g.F = natDegreeIdentity de (fun k => comapIffValuation (0, k)) := supportIdentity_33 m0 g 0
  have hG : g.G = natDegreeIdentity de (fun k => comapIffValuation (1, k)) := supportIdentity_33 m0 g 1
  refine ⟨⟨natDegreeIdentity de (fun k => φ (comapIffValuation (0, k))), natDegreeIdentity de (fun k => φ (comapIffValuation (1, k))), isHomogeneousInProof_29 _ _,
    isHomogeneousInProof_29 _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v hvImpl
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have hvalImpl : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (natDegreeIdentity de (fun k => φ (comapIffValuation (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (natDegreeIdentity de (fun k => comapIffValuation (i, k))) := by
      intro i
      rw [aevalEqPow, aevalEqPow, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (comapIffValuation (i, k))) = μ * comapIffValuation (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (comapIffValuation (i, k))) = s (φ (comapIffValuation (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply hvImpl
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.no_common_zero _ hv' with h | h
    · apply h
      have := hvalImpl 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := hvalImpl 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (natDegreeIdentity de (fun k => φ (comapIffValuation (0, k))))
    rw [lamEqAlgebraMap, hcomp 0, mulEqMvPolynomial, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (natDegreeIdentity de (fun k => φ (comapIffValuation (1, k))))
    rw [lamEqAlgebraMap, hcomp 1, mulEqMvPolynomial, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end ProjectiveLineDynamics.M
