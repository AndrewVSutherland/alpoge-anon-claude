module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ValueNonneg
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.SubringGt
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.MvPolynomial2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

namespace CorollariesLogCotangentCondition_7

theorem boundedDegree {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : Arithmetic.V.EffectiveForm.Bounded g q) (hg : g ≤ g') :
    Arithmetic.V.EffectiveForm.Bounded g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_44 {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (h : IntermediateFieldAdjoinCondition_2 g θ ρ ω) (hg : g ≤ g') :
    IntermediateFieldAdjoinCondition_2 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  refine ⟨h1, ⟨μ, hμ, boundedDegree arithmeticEffectiveForm_60 hg, hHbasis_15⟩, h3.trans hg, h4.trans hg, h5.trans hg, h6Impl.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, boundedDegree hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := h8Impl a b l
    exact ⟨q, boundedDegree hq hg, e⟩

theorem gBound_11 (g : ℕ) : g ≤ corollariesLogCotangent g := by
  unfold corollariesLogCotangent
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powBoundInProof_1138 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ corollariesLogCotangent g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold corollariesLogCotangent
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powBoundInProof_1233 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ corollariesLogCotangent g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ corollariesLogCotangent g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold corollariesLogCotangent
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem mvPolynomialLeFinrank_3 [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → CorollariesLogCotangentCarrier_2 r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (CorollariesLogCotangentCarrier_2 r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (mvPolynomialInProof_32 (w p.1 p.2)).support,
        logHeight₁ ((mvPolynomialInProof_32 (w p.1 p.2)).coeff α) ≤
      (corollariesLogCotangent g : ℝ) ^ 4 * t + (corollariesLogCotangent g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := powBoundInProof_1233 hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (CorollariesLogCotangentCarrier_2 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (cardLePow_63 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hFilterIdentity_3 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← hXIdentity_2] at hN hFilterIdentity_3 hK1 hK2
  obtain ⟨natStarIdentityGt, hFinrank_7⟩ : ∃ natStarIdentityGt : ℝ, natStarIdentityGt = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← hFinrank_7] at hw ⊢
  have hHcoordEachIdentity : 0 ≤ natStarIdentityGt := by
    rw [hFinrank_7]
    exact Nat.cast_nonneg _
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * natStarIdentityGt := ⟨_, rfl⟩
  rw [← hAlgebraMapEqAeval] at hw
  have hY : 0 ≤ Y := by
    rw [hAlgebraMapEqAeval]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) hHcoordEachIdentity)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (mvPolynomialInProof_32 (w p.1 p.2)).support, logHeight₁ ((mvPolynomialInProof_32 (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * natStarIdentityGt) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have cardInProof_126 : (Fintype.card (CorollariesLogCotangentCarrier_2 r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * natStarIdentityGt ≤ N * Y + N ^ 2 * natStarIdentityGt :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) hHcoordEachIdentity)
    calc ∑ α ∈ (mvPolynomialInProof_32 (w d i)).support, logHeight₁ ((mvPolynomialInProof_32 (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := mvPolynomialLeLogHeight _
      _ ≤ ∑ _e : CorollariesLogCotangentCarrier_2 r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * natStarIdentityGt) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (CorollariesLogCotangentCarrier_2 r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * natStarIdentityGt) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * natStarIdentityGt) := mul_le_mul cardInProof_126 hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) hHcoordEachIdentity)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast hFilterIdentity_3
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * natStarIdentityGt) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * natStarIdentityGt)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * natStarIdentityGt)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) hHcoordEachIdentity)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * natStarIdentityGt := by
        rw [hAlgebraMapEqAeval]
        ring
    _ ≤ (corollariesLogCotangent g : ℝ) ^ 4 * t + (corollariesLogCotangent g : ℝ) ^ 5 * natStarIdentityGt :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) hHcoordEachIdentity)

theorem mvPolynomialLePow_26 {a c S t δ natStarIdentityGt q mvPolynomialInProof_15 Bd : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hHcoordEachIdentity : 0 ≤ natStarIdentityGt) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * natStarIdentityGt) (h : mvPolynomialInProof_15 ≤ a * (c + S) + Bd * δ) :
    mvPolynomialInProof_15 ≤ a * q ^ 4 * (c + t) + (Bd + a * q ^ 5 * natStarIdentityGt) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * natStarIdentityGt ≤ q ^ 5 * natStarIdentityGt * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) hHcoordEachIdentity) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * natStarIdentityGt * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end CorollariesLogCotangentCondition_7

open CorollariesLogCotangentCondition_7 LogForms in
theorem pushNegHy : CorollariesLogCotangentCondition_7 := by
  intro A B boundedDegreeGBound g k _ _ θ r ι ι' _ _ ρ hρ ω G hspImpl hclImpl hD hPowEqMatrix σ hEqInvOfMulEqOneLeftIdentity hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.lamNeZero (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have hHyIdentity_3 : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.SrcCompatAevalIffTgtData fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs hzeroImpl hFinrankIdentity using fun d : Fin (g ^ 2 + 1) =>
    existsIsUnitEval hμ arithmeticEffectiveForm_60 hHbasis_15 hσ hPowEqMatrix F F' E y' b hHyIdentity_3 (d : ℕ)
  have hHomogeneousIdentity_6 : Homogeneous fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => mvPolynomialInProof_32 (w p.1 p.2) :=
    fun p => ⟨_, mvPolynomialIsHomogeneous_18 _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (CorollariesLogCotangentCarrier_2 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (cardLePow_63 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ corollariesLogCotangent g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (powBoundInProof_1138 hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have hdegImpl : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (mvPolynomialInProof_32 (w p.1 p.2)).totalDegree ≤ corollariesLogCotangent g :=
    fun p => (mvPolynomialIsHomogeneous_18 _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ corollariesLogCotangent g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (powBoundInProof_1138 hr))
      omega)
  have haveILimUnder : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have hdiscInProof_2 : P.subringInProof_3 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => mvPolynomialInProof_32 (w p.1 p.2) := by
    rw [Point.SrcCompatAevalIffTgtData.subringIffEval hHomogeneousIdentity_6 hP]
    rintro ⟨d, i⟩
    rw [aevalEqAlgebraMap_28]
    refine (hzeroImpl d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', hHPQSubringGt, hPQ'⟩ := subringGt_14 hρ G hEqInvOfMulEqOneLeftIdentity ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := mvPolynomialEqZero_5 hρ G hEqInvOfMulEqOneLeftIdentity hP hHPQSubringGt hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases boundedDegreeGBound (corollariesLogCotangent g) k θ r ι _ ρ hρ ω G hspImpl hclImpl (boundedDegree_44 hD (gBound_11 g)) F E _ hHomogeneousIdentity_6 hcard
    hdegImpl z P hP hdiscInProof_2 with ⟨H, hH, hboundInProof_3⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := hboundInProof_3 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := Point.repInProof (P + c)
    rw [Point.SrcCompatAevalIffTgtData.subringIffEval hHomogeneousIdentity_6 hx] at hon
    refine subringInProof_288 hρ G hEqInvOfMulEqOneLeftIdentity hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (mvPolynomialInProof_292 (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (hzeroImpl ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← aevalEqAlgebraMap_28]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (mvPolynomialInProof_292 (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := lawLePow (hσ i) (hPowEqMatrix j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := mvPolynomialLeFinrank_3 hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := hFinrankIdentity d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have hq1Impl : (1 : ℝ) ≤ corollariesLogCotangent g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold corollariesLogCotangent; positivity)
    have := mvPolynomialLePow_26 (Nat.cast_nonneg _) (ω.valueNonneg_45 z) (Nat.cast_nonneg _) hq1Impl hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end Corollaries.LogCotangent
