module
public import P.EllipticGaloisImages.AuxiliaryFunctions.Corollaries
public import P.EllipticGaloisImages.AuxiliaryFunctions.MvPolynomialLeAnalyticOrderAt

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p}
  {m : matrixZMod_2 p → Fin r → Fin r → subringInProof_6 p} {R : matrixZMod_2 p → ℍ → ℍ → ℂ}

private theorem appBound (S : Finset SL(2, ℤ)) (hS : ∀ g ∈ S, -g ∈ S) :
    ∃ H ⊆ S, 2 * H.card = S.card ∧ ∀ g ∈ H, -g ∉ H := by
  classical
  let P : SL(2, ℤ) → Prop := fun g => 0 < g.1 1 0 ∨ g.1 1 0 = 0 ∧ 0 < g.1 1 1
  have hP : ∀ g, P (-g) ↔ ¬ P g := by
    intro g
    have hdetImpl := g.2
    rw [Matrix.det_fin_two] at hdetImpl
    have hNeInProof : g.1 1 0 ≠ 0 ∨ g.1 1 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at hdetImpl
      simp at hdetImpl
    simp only [P, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    omega
  refine ⟨S.filter P, Finset.filter_subset _ _, ?_, fun g hg hng =>
    (hP g).mp (Finset.mem_filter.mp hng).2 (Finset.mem_filter.mp hg).2⟩
  have hcard : (S.filter fun g => ¬ P g).card = (S.filter P).card := by
    refine Finset.card_nbij' (fun g => -g) (fun g => -g) ?_ ?_ (fun g _ => neg_neg g)
      (fun g _ => neg_neg g)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, (hP g).mpr hg'.2⟩)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, fun h => (hP g).mp h hg'.2⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  omega

private theorem cardIdentity_68 (hJImpl : CorollariesCondition) (hS : CardCondition_13) (τ w : ℍ) :
    ∃ G : Finset SL(2, ℤ), (∀ g ∈ G, g • τ = w ∧ -g ∉ G) ∧
      G.card = if modularFormDiscriminant w = modularFormDiscriminant τ then corollariesInProof_66 τ else 0 := by
  classical
  split_ifs with hj
  swap
  · exact ⟨∅, by simp, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (hJImpl.2 τ w).mp hj.symm
  have hcard : Nat.card {g : SL(2, ℤ) // g • τ = τ} = 2 * corollariesInProof_66 τ := hS τ
  have hfin : Finite {g : SL(2, ℤ) // g • τ = τ} := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard]
    unfold corollariesInProof_66
    split_ifs <;> simp
  have hfin' : {g : SL(2, ℤ) | g • τ = τ}.Finite := hfin
  obtain ⟨H, hdropHyp, hH, hneg⟩ := appBound hfin'.toFinset fun g hg => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg ⊢
    rwa [ModularGroup.SL_neg_smul]
  have hcardImpl : hfin'.toFinset.card = 2 * corollariesInProof_66 τ := by
    rw [← hcard, ← Set.ncard_eq_toFinset_card _ hfin']
    rfl
  refine ⟨H.image (g₀ * ·), ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨?_, fun hc => ?_⟩
    · have : u • τ = τ := by simpa using hdropHyp hu
      rw [mul_smul, this, hg₀]
    · obtain ⟨v, hvImpl, hvu⟩ := Finset.mem_image.mp hc
      rw [← mul_neg, mul_right_inj] at hvu
      exact hneg u hu (hvu ▸ hvImpl)
  · rw [Finset.card_image_of_injective _ (mul_right_injective g₀)]
    omega

private def matrixInProof_427 (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.2.2 : ℤ), -x.2.1; 0, x.1]

private theorem nullConditionMatrix_3 {τ₁ τ₂ : ℍ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    {g : SL(2, ℤ)} (hg : g • τ₁ = ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) :
    NullCondition (matrixInProof_427 x * g.1) τ₁ τ₂ := by
  have himImpl : 0 < ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2).im := by
    have := τ₂.im_pos
    suffices 0 < (x.1 : ℝ) * τ₂.im / x.2.2 by simpa [Complex.div_natCast_im]
    positivity
  have hw := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [ofComplex_apply_of_im_pos himImpl, coe_specialLinearGroup_apply, algebraMap_int_eq,
    eq_intCast, Complex.ofReal_intCast] at hw
  have hden : (g.1 1 0 : ℂ) * τ₁ + g.1 1 1 ≠ 0 := by
    intro h0
    rw [← hw, h0, div_zero, Complex.zero_im] at himImpl
    exact lt_irrefl _ himImpl
  have hd' : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_eq_div_iff hden hd'] at hw
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, g.2, matrixInProof_427, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    positivity
  · suffices (((x.2.2 : ℂ) * g.1 0 0 - x.2.1 * g.1 1 0) * τ₁ + (x.2.2 * g.1 0 1 - x.2.1 * g.1 1 1) =
        (x.1 * g.1 1 0 * τ₁ + x.1 * g.1 1 1) * τ₂) by
      simpa [matrixInProof_427, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    linear_combination hw

private theorem xIdentity_83 {x x' : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hb : x.2.1 < x.2.2)
    (hb' : x'.2.1 < x'.2.2) {g g' : SL(2, ℤ)} (h : matrixInProof_427 x * g.1 = matrixInProof_427 x' * g'.1) :
    x = x' ∧ g = g' := by
  have hu : matrixInProof_427 x * (g * g'⁻¹).1 = matrixInProof_427 x' := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_one]
  rw [← mul_inv_eq_one (a := g)]
  generalize g * g'⁻¹ = u at hu
  have mulIdentity_22 : x.2.2 * u.1 0 0 + -(x.2.1 * u.1 1 0) = x'.2.2 := by
    simpa [matrixInProof_427, Matrix.mul_apply] using congrFun (congrFun hu 0) 0
  have hPermIdentity : x.2.2 * u.1 0 1 + -(x.2.1 * u.1 1 1) = -x'.2.1 := by
    simpa [matrixInProof_427, Matrix.mul_apply] using congrFun (congrFun hu 0) 1
  have subNeZero : u.1 1 0 = 0 := by
    simpa [matrixInProof_427, Matrix.mul_apply, ha.ne'] using congrFun (congrFun hu 1) 0
  have e11 : x.1 * u.1 1 1 = x'.1 := by
    simpa [matrixInProof_427, Matrix.mul_apply] using congrFun (congrFun hu 1) 1
  have hdetImpl := u.2
  rw [Matrix.det_fin_two, subNeZero, mul_zero, sub_zero] at hdetImpl
  have ha' : (0 : ℤ) < x.1 := by exact_mod_cast ha
  have hAlgebraMapEqMapPow_4 : u.1 1 1 = 1 := by
    have h0 : (0 : ℤ) ≤ x'.1 := by positivity
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdetImpl with h1 | h1
    · exact h1.2
    · rw [h1.2] at e11
      omega
  rw [hAlgebraMapEqMapPow_4, mul_one] at hdetImpl e11 hPermIdentity
  rw [hdetImpl, subNeZero] at mulIdentity_22
  have hLeAntisymmIdentity_2 : u.1 0 1 = 0 := by
    have h1 : (x.2.1 : ℤ) < x.2.2 := by exact_mod_cast hb
    have h2 : (x'.2.1 : ℤ) < x'.2.2 := by exact_mod_cast hb'
    have h3 : (0 : ℤ) ≤ x.2.1 := by positivity
    have h4 : (0 : ℤ) ≤ x'.2.1 := by positivity
    rcases lt_trichotomy (u.1 0 1) 0 with hn | hz | hpos
    · nlinarith
    · exact hz
    · nlinarith
  rw [hLeAntisymmIdentity_2] at hPermIdentity
  refine ⟨Prod.ext (by omega) (Prod.ext (by omega) (by omega)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hAlgebraMapEqMapPow_4, hLeAntisymmIdentity_2, subNeZero, hdetImpl]

private theorem zModEqMvPolynomial (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    mvPolynomialInProof_27 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = mvPolynomialInProof_27 c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at h1
  have hmapImpl : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold mvPolynomialInProof_27
  rw [Matrix.det_mul, g.2, mul_one, hmapImpl]
  exact if_congr hiff rfl h1

private theorem univEqUnivFilter (H : DetModularGroupCondition t N₀ m₀ c F) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZMod_2 p => ψ.det = t), mvPolynomialInProof_27 c ψ (matrixInProof_427 x * g.1) =
      univFilter c t !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrixInProof_427 x := by
    simp [matrixInProof_427, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold univFilter
  rw [hadj]
  symm
  refine Finset.sum_nbij' (fun ψ => ψ * u.1) (fun ψ => ψ * (u⁻¹).1) ?_ ?_ ?_ ?_ ?_
  · intro ψ hψ
    simpa [Matrix.det_mul, u.2] using hψ
  · intro ψ hψ
    simpa [Matrix.det_mul, (u⁻¹).2, -Matrix.SpecialLinearGroup.coe_inv] using hψ
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ hψ
    exact (zModEqMvPolynomial H (Finset.mem_filter.mp hψ).2 _ g).symm

private theorem mvPolynomialIdentity_145 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : 0 < X.det) :
    0 ≤ mvPolynomialInProof_27 c ψ X ∧ (¬ SupportedCondition ψ X → mvPolynomialInProof_27 c ψ X = 0) := by
  obtain ⟨-, -, -, hlowImpl, -, -, hw, -⟩ := H.2.2 ψ hψ
  unfold mvPolynomialInProof_27
  split_ifs
  · simp
  rcases lt_or_ge (m₀ : ℤ) X.det with hm | hm
  · simp [hlowImpl _ _ (neg_lt_neg hm)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have hdetImpl : ((k : ℕ) : ZMod p) = (X.map ((↑) : ℤ → ZMod p)).det := by
    have := (Int.castRingHom (ZMod p)).map_det X
    rw [hk] at this
    simpa using this
  obtain ⟨h1, h2⟩ := hw k _ (by omega) (by omega) hdetImpl
  rw [hk]
  have h0 : 0 ≤ zModExp ψ (X.map ((↑) : ℤ → ZMod p)) k := by
    unfold zModExp
    positivity
  have hc : 0 ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := by
    have : (0 : ℝ) ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := le_trans (by positivity) h1
    exact_mod_cast this
  refine ⟨hc, fun hM => le_antisymm ?_ hc⟩
  rw [SupportedCondition, not_or] at hM
  have hM1 : ¬ zMod_12 (X.map ((↑) : ℤ → ZMod p)) ψ = 0 := hM.1
  rw [zModExp_3, ite_eq_right hM1, ite_eq_right hM.2, add_zero, mul_zero] at h2
  exact_mod_cast h2

private theorem nullConditionEqUniv (hJImpl : CorollariesCondition) (hS : CardCondition_13) (H : DetModularGroupCondition t N₀ m₀ c F)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, NullCondition X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ rangeFilter_3 k,
        (24 * univFilter c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if modularFormDiscriminant (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modularFormDiscriminant τ₁ then corollariesInProof_66 τ₁ else 0) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZMod_2 p => ψ.det = t),
        (24 * ∑ X ∈ s, mvPolynomialInProof_27 c ψ X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    cardIdentity_68 hJImpl hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (rangeFilter_3 k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrixInProof_427 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, rangeFilter_3, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have hcar : ∀ i ∈ I, NullCondition (f i) τ₁ τ₂ := fun i hi =>
    nullConditionMatrix_3 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := xIdentity_83 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨hcar _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrixInProof_427 x' * g'.1 = matrixInProof_427 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := xIdentity_83 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ i ∈ I, 0 ≤ mvPolynomialInProof_27 c ψ (f i) := fun ψ hψ i hi =>
    (mvPolynomialIdentity_145 H hψ (hcar i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ.filter (fun ψ : matrixZMod_2 p => ψ.det = t),
      ((24 * ∑ X ∈ I.image f, mvPolynomialInProof_27 c ψ X).toNat : ℤ) =
        ∑ i ∈ I, 24 * mvPolynomialInProof_27 c ψ (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (Finset.mem_filter.mp hψ).2))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have htermImpl : ∀ g ∈ G x, ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZMod_2 p => ψ.det = t),
      24 * mvPolynomialInProof_27 c ψ (f ⟨k, x, g⟩) =
        ((24 * univFilter c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← univEqUnivFilter H x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (Finset.mem_filter.mp hψ).2 _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl htermImpl, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem CoreMatrixZModSubringQParamData.lamNeZero (hF : PrimeMatrixCondition_3) (hJImpl : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition) (hS : CardCondition_13)
    (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0)
    (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R) (ψ : matrixZMod_2 p) (τ₁ τ₂ : ℍ) (hψ : ψ.det = t)
    (hX : ∀ X, NullCondition X τ₁ τ₂ → SupportedCondition ψ X → ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) :
    R ψ τ₁ τ₂ ≠ 0 := by
  obtain ⟨s, hs, hsum⟩ := nullConditionEqUniv hJImpl hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hprodImpl := analyticOrderAtIdentity (Finset.univ.filter fun ψ : matrixZMod_2 p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.analyticAtGtOfComplex (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq hJImpl H ht τ₁] at hprodImpl
  rw [analyticOrderAtEqIcc hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at hprodImpl
  have hle := addSumEraseCastAddLe _ _ (fun ψ => (24 * ∑ X ∈ s, mvPolynomialInProof_27 c ψ X).toNat)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩)
    (fun ψ' hψ' => h.mvPolynomialLeAnalyticOrderAt hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs)
    hprodImpl.ge
  have hzeroImpl : ∑ X ∈ s, mvPolynomialInProof_27 c ψ X = 0 := by
    refine Finset.sum_eq_zero fun X hXs => ?_
    by_cases hM : SupportedCondition ψ X
    · exact ite_eq_left (hX X (hs X hXs).1 hM)
    · exact (mvPolynomialIdentity_145 H hψ (hs X hXs).1.1).2 hM
  simp only [hzeroImpl, mul_zero, Int.toNat_zero, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  simpa using ((h.analyticAtGtOfComplex hψ τ₁ τ₂).analyticOrderAt_eq_zero).mp hle

end Corollaries
