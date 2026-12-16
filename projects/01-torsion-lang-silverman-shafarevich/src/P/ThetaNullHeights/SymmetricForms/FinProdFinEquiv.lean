module
public import P.ThetaNullHeights.SymmetricForms.MatrixMvPolynomialCondition
public import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition

open Height MvPolynomial Module Matrix NumberField

section HyperbolicUniformPointsCondition

variable {K : Type} [Field K] [NumberField K]

theorem logHeightIdentity_21 {ι : Type} [Finite ι] (j : K →+* ℂ) {u v : ι → K} (hu : u ≠ 0) {l : ℂ}
    (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have hjaImpl : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem logHeightEqZero_2 {ι : Type} [Finite ι] {A : ι → K} (hA : ∀ a, A a = 0 ∨ A a = 1) :
    logHeight A = 0 := by
  rw [logHeight_eq_logHeight_restrict_support]
  have h1 : (fun a : A.support => A a.val) = 1 := by
    funext a
    exact (hA a.val).resolve_left a.prop
  rw [h1, logHeight_one]

theorem logHeightBound_99 {ι ι' : Type} [Finite ι] [Finite ι'] (x : ι → K) (y : ι' → K) :
    logHeight (fun p : ι × ι' => x p.1 * y p.2) ≤ logHeight x + logHeight y := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun p : ι × ι' => (0 : ι → K) p.1 * y p.2) = 0 := by funext p; simp
    rw [h0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
  by_cases hy : y = 0
  · subst hy
    have h0 : (fun p : ι × ι' => x p.1 * (0 : ι' → K) p.2) = 0 := by funext p; simp
    rw [h0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
  exact (logHeight_fun_mul_eq hx hy).le

theorem logHeightGt_3 {ι : Type} [Finite ι] (x : ι → K) (m : ℕ) :
    logHeight (fun μ : Fin m → ι => ∏ r, x (μ r)) ≤ m * logHeight x := by
  by_cases hx : x = 0
  · subst hx
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [logHeight_eq_zero_of_subsingleton]
      simp
    · have h0 : (fun μ : Fin m → ι => ∏ r, (0 : ι → K) (μ r)) = 0 := by
        funext μ
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) rfl
      rw [h0, logHeight_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  · have h := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => ι) (x := fun _ => x) (fun _ => hx)
    rw [h]
    simp

end HyperbolicUniformPointsCondition

section Algebra

theorem finsuppIdentity_105 {σ : Type} (μ : σ →₀ ℕ) :
    ∃ v : Fin (Finsupp.weight 1 μ) → σ, ∑ t, Finsupp.single (v t) 1 = μ := by
  classical
  refine Finsupp.induction
    (motive := fun μ => ∃ v : Fin (Finsupp.weight 1 μ) → σ, ∑ t, Finsupp.single (v t) 1 = μ)
    μ ?_ ?_
  · have : IsEmpty (Fin (Finsupp.weight 1 (0 : σ →₀ ℕ))) := by rw [map_zero]; infer_instance
    exact ⟨isEmptyElim, by simp⟩
  · rintro a k μ - - ⟨v, hvImpl⟩
    have hdegImpl : Finsupp.weight 1 (Finsupp.single a k + μ) = k + Finsupp.weight 1 μ := by
      rw [map_add]
      simp [Finsupp.weight_apply]
    refine ⟨Fin.append (fun _ : Fin k => a) v ∘ Fin.cast hdegImpl, ?_⟩
    rw [show (∑ t, Finsupp.single ((Fin.append (fun _ : Fin k => a) v ∘ Fin.cast hdegImpl) t) 1) =
        ∑ t, Finsupp.single (Fin.append (fun _ : Fin k => a) v t) 1 from
      Fintype.sum_equiv (finCongr hdegImpl) _ _ (fun _ => rfl), Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hvImpl]

theorem prodIdentity_173 {α β R : Type} [Fintype α] [Fintype β] [CommMonoidWithZero R] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (f : α → β → R) :
    ∏ a, ∏ b, (if p a b then f a b else 0) = if ∀ a b, p a b then ∏ a, ∏ b, f a b else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨a, b, hab⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hab))

theorem finsuppIdentity_112 {σ R : Type} [CommSemiring R] {ψ : MvPolynomial σ R} {D : ℕ}
    (hψ : ψ.IsHomogeneous D) :
    ∃ v : ψ.support → Fin D → σ, ∀ μ, ∑ t, Finsupp.single (v μ t) 1 = μ.val := by
  choose w hw using fun μ : ψ.support => finsuppIdentity_105 μ.val
  have hd : ∀ μ : ψ.support, Finsupp.weight 1 μ.val = D := fun μ => hψ (mem_support_iff.mp μ.prop)
  refine ⟨fun μ t => w μ (t.cast (hd μ).symm), fun μ => ?_⟩
  rw [← hw μ]
  exact Fintype.sum_equiv (finCongr (hd μ).symm) _ _ (fun _ => rfl)

theorem aevalIdentity_509 {σ τ ε L K : Type} [Fintype ε] [CommRing L] [CommRing K] (i : L →+* K)
    (H : ε → σ → L)
    (Ψ : MvPolynomial (τ × σ) L) :
    map i (aeval (fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e)) Ψ) =
      aeval (fun q : τ × σ => ∑ e, C (i (H e q.2)) * X (q.1, e)) (map i Ψ) := by
  have h : (map i).comp (aeval fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e)).toRingHom =
      (aeval fun q : τ × σ => ∑ e, C (i (H e q.2)) * X (q.1, e)).toRingHom.comp (map i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro q
      simp
  exact DFunLike.congr_fun h Ψ

theorem aevalGtIsHomogeneous {σ τ ε R : Type} [Fintype ε] [CommRing R] (H : ε → σ → R)
    {Ψ : MvPolynomial (τ × σ) R} {D : ℕ} (hΨ : Ψ.IsHomogeneous D) :
    (aeval (fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e)) Ψ).IsHomogeneous D := by
  have h1 := hΨ.eval₂ (C : R →+* MvPolynomial (τ × ε) R) (fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e))
    (fun r => isHomogeneous_C _ r)
    (fun q => IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h1
  rwa [aeval_def, algebraMap_eq]

theorem aevalNeZero_57 {τ : Type} {g : ℕ} {Λ : Matrix (Fin g) (Fin g) ℂ} (hΛ : IsUnit Λ.det)
    {Ψ : MvPolynomial (τ × Fin g) ℂ} (hΨ : Ψ ≠ 0) :
    aeval (fun q : τ × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) Ψ ≠ 0 := by
  intro h0
  apply hΨ
  have hcomp : (aeval fun q : τ × Fin g => ∑ l, C (Λ l q.2) * X (q.1, l)).comp
      (aeval fun q : τ × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) = AlgHom.id ℂ _ := by
    ext q
    simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, AlgHom.id_apply, algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ l', ∑ l, Λ⁻¹ l q.2 * Λ l' l = (Λ * Λ⁻¹) l' q.2 := fun l' => by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp_rw [h1, Matrix.mul_nonsing_inv _ hΛ, Matrix.one_apply]
    simp
  have := congrArg (fun p => (aeval fun q : τ × Fin g => ∑ l, C (Λ l q.2) * X (q.1, l)) p) h0
  simp only [map_zero] at this
  rw [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] at this
  exact this

end Algebra

variable {g M : ℕ}

theorem matrixDetEqDet {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] (i : L →+* ℂ)
    {H : EvenCarrier g M → Fin g → L} {Λ : Matrix (Fin g) (Fin g) ℂ}
    (evalPderiv_4 : ∀ e, prodCexp_4 τ e = (i ∘ H e) ᵥ* Λ) (E : Fin g → EvenCarrier g M) :
    matrixDet_5 M τ (Subtype.val ∘ E) = Λ.det * i (Matrix.of fun a l => H (E a) l).det := by
  have h1 : (Matrix.of fun a j => prodCexp {j} M τ 0 ((Subtype.val ∘ E) a)) =
      (i.mapMatrix (Matrix.of fun a l => H (E a) l)) * Λ := by
    ext a l
    have h2 := congrFun (evalPderiv_4 (E a)) l
    simp only [prodCexp_4] at h2
    simp [Matrix.mul_apply, h2, Matrix.vecMul, dotProduct]
  rw [matrixDet_5, h1, Matrix.det_mul, ← RingHom.map_det, mul_comm]

def cardInProof (g M D m : ℕ) : ℕ :=
  Nat.card ((Fin m → Fin (4 * g ^ 4) × EvenCarrier g M → Fin (D + 1)) ×
    ((Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) × Fin g)))

theorem finsuppBound_17 {σ : Type} (d : σ →₀ ℕ) (p : σ) : d p ≤ Finsupp.weight 1 d := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hp : p ∈ d.support
  · exact le_trans (by simp) (Finset.single_le_sum (f := fun i => d i • (1 : σ → ℕ) i)
      (fun _ _ => Nat.zero_le _) hp)
  · have h0 : d p = 0 := by simpa using hp
    simp [h0]

def mvPolynomialInProof_780 {s : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → EvenCarrier g M)
    (p : Fin s × EvenCarrier g M) : MvPolynomial (Fin s × Fin g) ℂ :=
  ∑ j, if E j = p.2 then rename (fun l => (p.1, l)) (mvPolynomialInProof_264 τ (E, j)) else 0

def finProdFinEquivInProof_7 {s m D : ℕ} {S : Type} (v : S → Fin D → Fin s × EvenCarrier g M) (μs : Fin m → S)
    (F : Fin m → Fin D → Fin g) (E : Fin g → EvenCarrier g M) (u : Fin (m * D)) :
    Fin s × (Fin g → EvenCarrier g M) × Fin g :=
  ((v (μs (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2).1, E,
    F (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)

theorem prodIdentity_143 (hP : MvPolynomialMvPolynomialCondition_4) {s m D : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (hh : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
    (permInProof_12 : ∀ c P, hh c P = evalCexp τ c P) (c : Fin s → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
    {S : Type} [Fintype S] (a : S → ℂ) (v : S → Fin D → Fin s × EvenCarrier g M)
    (E : Fin g → EvenCarrier g M) :
    mvPolynomialInProof_340 hh c (aeval (mvPolynomialInProof_780 τ E) ((∑ μ, C (a μ) * ∏ t, X (v μ t)) ^ m)) =
      ∑ μs : Fin m → S, ∑ F : Fin m → Fin D → Fin g, (∏ r, a (μs r)) *
        if ∀ r t, E (F r t) = (v (μs r) t).2 then evalCexpMvPolynomial τ (c, finProdFinEquivInProof_7 v μs F E) else 0 := by
  classical
  rw [← Fin.prod_const, Fintype.prod_sum]
  simp only [map_sum, map_prod, map_mul, aeval_C, aeval_X, algebraMap_eq, mvPolynomialInProof_780]
  refine Finset.sum_congr rfl fun μs _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  simp_rw [Fintype.prod_sum, prodIdentity_173]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [C_mul', map_smul, smul_eq_mul]
  by_cases hF : ∀ r t, E (F r t) = (v (μs r) t).2
  · rw [ite_eq_left hF, ite_eq_left hF]
    congr 1
    rw [← Fintype.prod_prod_type']
    rw [show (∏ x : Fin m × Fin D, rename (fun l => ((v (μs x.1) x.2).1, l)) (mvPolynomialInProof_264 τ (E, F x.1 x.2))) =
        ∏ u : Fin (m * D), rename (fun l => ((finProdFinEquivInProof_7 v μs F E u).1, l))
          (mvPolynomialInProof_264 τ (finProdFinEquivInProof_7 v μs F E u).2) from
      (Equiv.prod_comp finProdFinEquiv.symm
        (fun x : Fin m × Fin D => rename (fun l => ((v (μs x.1) x.2).1, l)) (mvPolynomialInProof_264 τ (E, F x.1 x.2)))).symm]
    rw [hP]
    simp only [evalCexpMvPolynomial, permInProof_12]
  · rw [ite_eq_right hF, ite_eq_right hF, map_zero]

theorem logHeightMatrix_2 (hL : MatrixSiegelCondition_127) (hS : MvPolynomialTotalDegreeCondition_38) (hP : MvPolynomialMvPolynomialCondition_4)
    (hC : MatrixMvPolynomialCondition_16)
    {n' D m : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {L : Type} [Field L] [NumberField L]
    (i : L →+* ℂ) (H : EvenCarrier g M → Fin g → L) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (evalPderiv_4 : ∀ e, prodCexp_4 τ e = (i ∘ H e) ᵥ* Λ)
    (hD0 : (fun E : Fin g → EvenCarrier g M => matrixDet_5 M τ (Subtype.val ∘ E)) ≠ 0)
    (Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) L) (hΨ : Ψ ≠ 0) (hhom : Ψ.IsHomogeneous D)
    (hdegImpl : m * D ≤ n')
    (hsep : ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n' →
      ∃ c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M, evalCexp τ c P ≠ 0) {mvPolynomialInProof_1023 : ℝ}
    (hFinrankIdentity : ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
      i'.comp (algebraMap L L') = i ∧
        ArithmeticAbelianHeightsCondition i' (evalCexpMvPolynomial (M := M) (s := 4 * g ^ 4) (D := m * D) τ) w ∧ logHeightFinrank_3 L w ≤ mvPolynomialInProof_1023) :
    (m * D : ℝ) * logHeight (fun E : Fin g → EvenCarrier g M => (Matrix.of fun a l => H (E a) l).det) ≤
      finrank ℚ L * Real.log (cardInProof g M D m) +
        m * coeffHeightImpl (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
          MvPolynomial (Fin (4 * g ^ 4) × EvenCarrier g M) L) + mvPolynomialInProof_1023 := by
  classical
  obtain ⟨L', _, _, _, i', W, hi', ⟨κ', hκ'⟩, hW⟩ := hFinrankIdentity
  set w : (Fin g → EvenCarrier g M) → L := fun E => (Matrix.of fun a l => H (E a) l).det with hw
  set ψ : MvPolynomial (Fin (4 * g ^ 4) × EvenCarrier g M) L :=
    aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ with hψ
  have hgd : ∀ E, matrixDet_5 M τ (Subtype.val ∘ E) = Λ.det * i (w E) := matrixDetEqDet i evalPderiv_4
  obtain ⟨E₀, distInProof_12⟩ := Function.ne_iff.mp hD0
  have markedIdealWithBoundarySame_5 : Λ.det * i (w E₀) ≠ 0 := by rw [← hgd]; exact distInProof_12
  have hValueNonneg_23 : Λ.det ≠ 0 := left_ne_zero_of_mul markedIdealWithBoundarySame_5
  have hΛ : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hValueNonneg_23
  have hw0 : w E₀ ≠ 0 := fun h => markedIdealWithBoundarySame_5 (by rw [h, map_zero, mul_zero])
  let hh : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ :=
    fun c => IsLinearMap.mk' (evalCexp τ c) (hL g M τ c hτ)
  have permInProof_12 : ∀ c P, hh c P = evalCexp τ c P := fun _ _ => rfl
  set toAffinePoint_50 := aeval (fun q : Fin (4 * g ^ 4) × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) (map i Ψ) with hMulLeLam
  have hMapNeZeroIffDistinct_3 : toAffinePoint_50 ≠ 0 := aevalNeZero_57 hΛ ((map_ne_zero_iff _ (map_injective i i.injective)).mpr hΨ)
  have hIsHomogeneousIdentity_9 : toAffinePoint_50.IsHomogeneous D := aevalGtIsHomogeneous (fun l j => Λ⁻¹ l j) (hhom.map i)
  obtain ⟨c, hc⟩ := hS g (4 * g ^ 4) n' _ hh (fun P hP0 hNatDegreeLeN => by simpa [permInProof_12] using hsep P hP0 hNatDegreeLeN) (toAffinePoint_50 ^ m)
    (pow_ne_zero _ hMapNeZeroIffDistinct_3) (by
      have h1 := (hIsHomogeneousIdentity_9.pow m).totalDegree_le
      have h2 : D * m = m * D := mul_comm _ _
      omega)
  set σ := mvPolynomialInProof_340 hh c (toAffinePoint_50 ^ m) with hσ
  have hSubalgebraIdentity_7 : ψ.IsHomogeneous D := aevalGtIsHomogeneous H hhom
  obtain ⟨v, hvImpl⟩ := finsuppIdentity_112 hSubalgebraIdentity_7
  have hX : ∀ μ : ψ.support,
      ∏ t, (X (v μ t) : MvPolynomial (Fin (4 * g ^ 4) × EvenCarrier g M) ℂ) = monomial μ.val 1 := by
    intro μ
    rw [← hvImpl μ, monomial_sum_one]
    rfl
  have finsuppSingle_55 : map i ψ = ∑ μ : ψ.support, C (i (ψ.coeff μ)) * ∏ t, X (v μ t) := by
    conv_lhs => rw [ψ.as_sum]
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_monomial, hX, C_mul_monomial, mul_one]
  have hsub : ∀ E : Fin g → EvenCarrier g M,
      aeval (mvPolynomialInProof_780 τ E) (map i ψ) = C (matrixDet_5 M τ (Subtype.val ∘ E) ^ D) * toAffinePoint_50 := by
    intro E
    have h1 := hC g (4 * g ^ 4) D (EvenCarrier g M) (fun e => i ∘ H e) Λ E (map i Ψ) hΛ (hhom.map i)
    have h2 : (Matrix.of fun a => (i ∘ H (E a)) ᵥ* Λ) = Matrix.of fun a => prodCexp_4 τ (E a) := by
      ext a l
      simp [evalPderiv_4]
    rw [h2] at h1
    rw [hψ, aevalIdentity_509]
    exact h1
  have hidImpl : ∀ E, matrixDet_5 M τ (Subtype.val ∘ E) ^ (D * m) * σ =
      ∑ μs : Fin m → ψ.support, ∑ F : Fin m → Fin D → Fin g, (∏ r, i (ψ.coeff (μs r))) *
        if ∀ r t, E (F r t) = (v (μs r) t).2 then evalCexpMvPolynomial τ (c, finProdFinEquivInProof_7 v μs F E) else 0 := by
    intro E
    have h1 : mvPolynomialInProof_340 hh c (aeval (mvPolynomialInProof_780 τ E) ((map i ψ) ^ m)) =
        matrixDet_5 M τ (Subtype.val ∘ E) ^ (D * m) * σ := by
      rw [map_pow, hsub E, mul_pow, ← map_pow, ← pow_mul, C_mul', map_smul, smul_eq_mul]
    rw [← h1, finsuppSingle_55]
    exact prodIdentity_143 hP τ hh permInProof_12 c (fun μ : ψ.support => i (ψ.coeff μ)) v E
  let B : (Fin g → EvenCarrier g M) → L' := fun E =>
    ∑ μs : Fin m → ψ.support, ∑ F : Fin m → Fin D → Fin g,
    if ∀ r t, E (F r t) = (v (μs r) t).2 then
      (∏ r, algebraMap L L' (ψ.coeff (μs r))) * W (c, finProdFinEquivInProof_7 v μs F E) else 0
  have hIABound : ∀ a : L, i' (algebraMap L L' a) = i a := fun a => by rw [← hi']; rfl
  have hB : ∀ E, matrixDet_5 M τ (Subtype.val ∘ E) ^ (D * m) * σ = κ' * i' (B E) := by
    intro E
    rw [hidImpl E, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μs _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : ∀ r t, E (F r t) = (v (μs r) t).2
    · rw [ite_eq_left hF, ite_eq_left hF, map_mul, map_prod, hκ']
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hIABound]
      ring
    · rw [ite_eq_right hF, ite_eq_right hF, map_zero, mul_zero, mul_zero]
  let u : (Fin g → EvenCarrier g M) → L' := fun E => algebraMap L L' (w E) ^ (D * m)
  have algebraMapInProof_146 : σ ≠ 0 := hc
  have hu : ∀ E, i' (u E) = (κ' / (Λ.det ^ (D * m) * σ)) * i' (B E) := by
    intro E
    have h1 := hB E
    rw [hgd E, mul_pow] at h1
    simp only [u, map_pow, hIABound]
    field_simp
    linear_combination h1
  have hu0 : u ≠ 0 := fun h => pow_ne_zero _ ((map_ne_zero _).mpr hw0) (congrFun h E₀)
  have hCardEqBy_2 := logHeightIdentity_21 i' hu0 hu
  have hu' : logHeight u = ((D * m : ℕ) : ℝ) * (finrank L L' * logHeight w) := by
    have h1 : u = (algebraMap L L' ∘ w) ^ (D * m) := by
      funext E
      rfl
    rw [h1, logHeight_pow, Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank]
  let A : (Fin g → EvenCarrier g M) × ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) →
      CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) ×
        Fin g))) → L' := fun p =>
    if p.2.2 ∈ (Finset.univ.filter fun F : Fin m → Fin D → Fin g =>
        ∀ r t, p.1 (F r t) = (v (p.2.1 r) t).2).image
      (fun F => (c, finProdFinEquivInProof_7 v p.2.1 F p.1)) then 1 else 0
  let x : (Fin m → ψ.support) × ((Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) × Fin g)) → L' :=
    fun z => (∏ r, algebraMap L L' (ψ.coeff (z.1 r))) * W z.2
  have hBA : B = fun E => ∑ z, A (E, z) * x z := by
    funext E
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μs _ => ?_
    simp only [A, x, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image ?_, Finset.sum_filter]
    intro F₁ _ F₂ _ h
    funext r t
    have h1 := congrFun (congrArg Prod.snd h) (finProdFinEquiv (r, t))
    simpa [finProdFinEquivInProof_7] using h1
  have mvPolynomialCastRingHom_6 : logHeight A = 0 := logHeightEqZero_2 fun p => by
    simp only [A]
    split_ifs <;> simp
  have hlinImpl := logHeight_linearMap_apply_le A x
  rw [← hBA, mvPolynomialCastRingHom_6, add_zero] at hlinImpl
  have hx : logHeight x ≤ m * (finrank L L' * coeffHeightImpl ψ) + logHeight W := by
    have h1 : logHeight x ≤ _ := logHeightBound_99 (fun μs : Fin m → ψ.support =>
      ∏ r, algebraMap L L' (ψ.coeff (μs r))) W
    have h2 : logHeight (fun μs : Fin m → ψ.support => ∏ r, algebraMap L L' (ψ.coeff (μs r))) ≤
        m * logHeight (algebraMap L L' ∘ fun μ : ψ.support => ψ.coeff μ) :=
      logHeightGt_3 (algebraMap L L' ∘ fun μ : ψ.support => ψ.coeff μ) m
    have h3 := Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank (L' := L') (fun μ : ψ.support => ψ.coeff μ)
    have h4 : coeffHeightImpl ψ = logHeight fun μ : ψ.support => ψ.coeff μ := rfl
    rw [h3, ← h4] at h2
    linarith
  have hcard : Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) × Fin g))) ≤ cardInProof g M D m := by
    let enc : ψ.support → Fin (4 * g ^ 4) × EvenCarrier g M → Fin (D + 1) := fun μ p =>
      ⟨μ.val p, Nat.lt_succ_of_le ((finsuppBound_17 μ.val p).trans (hSubalgebraIdentity_7 (mem_support_iff.mp μ.prop)).le)⟩
    have xEmb : Function.Injective enc := by
      intro μ₁ μ₂ h
      apply Subtype.ext
      ext p
      exact congrArg Fin.val (congrFun h p)
    refine Nat.card_le_card_of_injective (fun z => (fun r => enc (z.1 r), z.2)) ?_
    intro z₁ z₂ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (funext fun r => xEmb (congrFun h.1 r)) h.2
  have hCompletionIdentityEqUnfold : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have htwImpl : (totalWeight L' : ℝ) = finrank ℚ L * finrank L L' := by
    rw [totalWeight_eq_finrank, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have hLogCard : Real.log (Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M ×
      CharZeroDerivationRankGermData g M) × (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) × Fin g)))) ≤
        Real.log (cardInProof g M D m) := by
    rcases Nat.eq_zero_or_pos (Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M ×
        CharZeroDerivationRankGermData g M) × (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) × Fin g))))
      with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
  have hWr : logHeight W = finrank L L' * logHeightFinrank_3 L W := by
    unfold logHeightFinrank_3
    field_simp
  have h5 : (finrank L L' : ℝ) * ((m * D : ℝ) * logHeight w) ≤ finrank L L' * (finrank ℚ L *
      Real.log (Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
        (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → EvenCarrier g M) × Fin g)))) +
        m * coeffHeightImpl ψ + logHeightFinrank_3 L W) := by
    have h1 := hlinImpl.trans (add_le_add le_rfl hx)
    rw [← hCardEqBy_2, hu', htwImpl, hWr] at h1
    push_cast at h1
    linarith
  have h6Impl := le_of_mul_le_mul_left h5 hCompletionIdentityEqUnfold
  have h7 := mul_le_mul_of_nonneg_left hLogCard (Nat.cast_nonneg (finrank ℚ L))
  linarith


end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition
