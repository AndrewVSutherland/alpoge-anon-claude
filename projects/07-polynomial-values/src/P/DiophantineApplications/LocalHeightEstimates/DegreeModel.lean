module
public import P.DiophantineApplications.LocalHeightEstimates.ValueLeOne
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

namespace NumberFieldCardCarrierCondition_12

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private theorem logLeOne : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem sumLeCard_2 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (f a) (∑ i ∈ s, f i)]

private theorem prodLeSum_3 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [mulLeAdd_2 (f a) (∏ i ∈ s, f i)]

private theorem logBound_10 (n : ℕ) : ht (n : F) ≤ n := by
  have h := natAbsBound (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private theorem detLeCard_8 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) {h : ℝ}
    (hA : ∀ i j, ht (A i j) ≤ h) :
    ht A.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * h + 1) := by
  rw [Matrix.det_apply]
  refine (sumLeCard_2 _ _).trans ?_
  have htermImpl : ∀ σ : Equiv.Perm ι,
      ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) + Real.log 2 ≤ Fintype.card ι * h + 1 := by
    intro σ
    have hp : ht (∏ i, A (σ i) i) ≤ Fintype.card ι * h := by
      refine (prodLeSum_3 _ _).trans ?_
      calc ∑ i, ht (A (σ i) i) ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hA _ _
        _ = Fintype.card ι * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs : ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ht (∏ i, A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
      · rw [e, one_smul]
      · rw [e, Units.neg_smul, one_smul, unfoldLogHeightEq_2]
    rw [hs]
    linarith [logLeOne]
  calc _ ≤ ∑ _σ : Equiv.Perm ι, ((Fintype.card ι : ℝ) * h + 1) :=
        Finset.sum_le_sum fun σ _ => htermImpl σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem evalLeRange_3 {p : F[X]} {s : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ s)
    (hc : ∀ j, ht (p.coeff j) ≤ H) {c : F} (hCLeH : ht c ≤ H) :
    ht (p.eval c) ≤ ((s + 1) * (s + 1) : ℕ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by omega)]
  refine (sumLeCard_2 _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ ((s + 1 : ℕ) : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := mulLeAdd_2 (p.coeff i) (c ^ i)
    rw [powEqMul_3] at h1
    have h2 := hc i
    have h0 := valueNonneg_2 c
    have h3 : (i : ℝ) * ht c ≤ s * H := by nlinarith
    have := logLeOne
    push_cast
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) * (1 + H)) := Finset.sum_le_sum htermImpl
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end HyperbolicUniformPointsCondition

section antidiagonalInProof_2

private theorem powBoundInProof_230 {G : ℕ → ℕ} (hG : ValuationCondition G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_604 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (powBoundInProof_230 hG j b)
    · rw [le_antisymm h h']

private theorem xLePow_26 {G : ℕ → ℕ} (hG : ValuationCondition G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (powBoundInProof_604 hG h b)

private theorem powLeMax_16 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := xLePow_26 hG hx (le_max_left i j)
  have hy' := xLePow_26 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem mulLeMax_8 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := xLePow_26 hG hx (le_max_left i j)
  have hy' := xLePow_26 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem addLeMax_17 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := xLePow_26 hG hx (le_max_left i j)
  have hy' := xLePow_26 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem cLePow_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powLeFactorial_14 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    g ^ 3 * (2 * g + 1) + g * (2 * g + 3) + 2 ≤ G^[99] g ∧
      g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 ≤ G^[99] g := by
  have hg0 : g ≤ G^[0] g := le_rfl
  have c1 := cLePow_6 hG (c := 1) (by norm_num) g
  have c2 := cLePow_6 hG (c := 2) (by norm_num) g
  have c3Impl := cLePow_6 hG (c := 3) (by norm_num) g
  have hA := addLeMax_17 hG (addLeMax_17 hG (mulLeMax_8 hG (powLeMax_16 hG hg0 c3Impl)
    (addLeMax_17 hG (mulLeMax_8 hG c2 hg0) c1)) (mulLeMax_8 hG hg0 (addLeMax_17 hG (mulLeMax_8 hG c2 hg0) c3Impl))) c2
  have hfactImpl := (Nat.factorial_le_pow g).trans (powLeMax_16 hG hg0 hg0)
  have hB := addLeMax_17 hG (addLeMax_17 hG (mulLeMax_8 hG hfactImpl (addLeMax_17 hG (mulLeMax_8 hG hg0
    (powLeMax_16 hG (addLeMax_17 hG (mulLeMax_8 hG c2 hg0) c1) c2)) c1)) hg0) c1
  exact ⟨xLePow_26 hG hA (by norm_num), xLePow_26 hG hB (by norm_num)⟩

end antidiagonalInProof_2

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valueIdentity_47 (hV : DerivationValuationCondition) (O : pointsImpl F K) {x d : K} (hx : x ∈ O.1)
    (hd : d ∈ O.1) (i : ℕ) : valueImpl O (x ^ i * d) = valueImpl O x ^ i * valueImpl O d := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hxi : x ^ i ∈ O.1 := pow_mem hx i
  rw [← hφ ⟨x ^ i * d, mul_mem hxi hd⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨d, hd⟩, ← map_pow, ← map_mul]
  rfl

end Values

end NumberFieldCardCarrierCondition_12

open NumberFieldCardCarrierCondition_12 MemMapRangeIterateMapZeroTheory in
theorem degreeModel : LiftCondition_226 := by
  intro hV _ G G' hL _ F K _ _ _ _ 𝓑 P₀ y g H q hS hP hN
  classical
  have hG := hL.1
  obtain ⟨hcnt, hfac⟩ := powLeFactorial_14 hG g
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.hTableLeAdd l l' a h
      have := hS.cardBound_5 l
      have := hS.cardBound_5 l'
      omega
  have hcard : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hH : 0 ≤ H := (valueNonneg_2 _).trans (hS.table 0 0 0 0)
  have cardLeOfAddLeRight : ∀ j, 𝓑.t ∈ (q j).1 ∧ ht (valueImpl (q j) 𝓑.t) ≤ H := fun j => (hP j).2.2 𝓑.t (Or.inl rfl)
  have hCoeffEqBy_2 : ∀ j a, 𝓑.ω a ∈ (q j).1 ∧ ht (valueImpl (q j) (𝓑.ω a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have hDLtQ : ∀ j a, 𝓑.dual a ∈ (q j).1 ∧ ht (valueImpl (q j) (𝓑.dual a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))
  set Δ : F → F := fun c => (matrixDet_12 𝓑.m 𝓑.table).eval c with hΔ
  set V : Matrix 𝓑.CardCarrier 𝓑.CardCarrier F := Matrix.of fun j b => valueImpl (q j) (𝓑.s b) with hV'
  set S₀ : Finset F := ((Finset.univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1))) ×ˢ
    Finset.range (2 * g + 1)).image fun p => (𝓑.table p.1.1 p.1.2.1 p.1.2.2).coeff p.2 with hCardIdentity_4
  set S₁ : Finset F := {((𝓑.m + 1 : F))⁻¹, V.det⁻¹} with hS₁
  set S₂ : Finset F := Finset.univ.biUnion fun j =>
    ({valueImpl (q j) 𝓑.t, (Δ (valueImpl (q j) 𝓑.t))⁻¹} ∪ Finset.univ.image fun a => valueImpl (q j) (𝓑.ω a)) ∪
      (Finset.range (Fintype.card 𝓑.CardCarrier + 1)).image fun e => (((e : ℕ) : F) - valueImpl (q j) 𝓑.t)⁻¹
    with hS₂
  set discriminantDerivTendsto : ℕ := g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 with hHDvdAlgebraMap
  have hFactorialIdentity_19 : (0 : ℝ) ≤ (g.factorial : ℝ) * (g * (2 * g + 1) ^ 2 + 1) := by positivity
  have hAddIdentity_404 : (g : ℝ) + 1 ≤ discriminantDerivTendsto := by rw [hHDvdAlgebraMap]; push_cast; linarith
  have hTable_2 : (1 : ℝ) ≤ discriminantDerivTendsto := by have : (0 : ℝ) ≤ g := by positivity
                                                           linarith
  have hfin : ∀ x : F, ht x ≤ discriminantDerivTendsto * (1 + H) → ht x ≤ G' g * (1 + H) := fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hfac.trans (hL.2 g)) (by linarith))
  refine ⟨(S₀ ∪ S₁ ∪ S₂).filter (· ≠ 0), ?_, ?_, ?_⟩
  ·
    refine (Finset.card_filter_le _ _).trans (le_trans ?_ (hcnt.trans (hL.2 g)))
    have h0 : S₀.card ≤ (𝓑.m + 1) ^ 3 * (2 * g + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Finset.card_range]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring_nf
      rfl
    have h1 : S₁.card ≤ 2 := Finset.card_le_two
    have h2 : S₂.card ≤ Fintype.card 𝓑.CardCarrier * (2 * g + 3) := by
      have hj : ∀ j, (({valueImpl (q j) 𝓑.t, (Δ (valueImpl (q j) 𝓑.t))⁻¹} ∪
          Finset.univ.image fun a => valueImpl (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.CardCarrier + 1)).image
            (fun e => (((e : ℕ) : F) - valueImpl (q j) 𝓑.t)⁻¹)).card ≤ 2 * g + 3 := by
        intro j
        refine (Finset.card_union_le _ _).trans ?_
        have ha := (Finset.card_union_le ({valueImpl (q j) 𝓑.t, (Δ (valueImpl (q j) 𝓑.t))⁻¹} : Finset F)
          (Finset.univ.image fun a => valueImpl (q j) (𝓑.ω a))).trans
          (Nat.add_le_add Finset.card_le_two Finset.card_image_le)
        have hb := (Finset.card_image_le (s := Finset.range (Fintype.card 𝓑.CardCarrier + 1))
          (f := fun e => (((e : ℕ) : F) - valueImpl (q j) 𝓑.t)⁻¹))
        rw [Finset.card_range] at hb
        rw [Finset.card_univ, Fintype.card_fin] at ha
        omega
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : (S₀ ∪ S₁ ∪ S₂).card ≤ S₀.card + S₁.card + S₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le S₀ S₁) _)
    have h4 : (𝓑.m + 1) ^ 3 * (2 * g + 1) ≤ g ^ 3 * (2 * g + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3)
    have h5 : Fintype.card 𝓑.CardCarrier * (2 * g + 3) ≤ g * (2 * g + 3) := Nat.mul_le_mul_right _ hcard
    omega
  ·
    intro s hs
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    refine ⟨hs0, hfin s ?_⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · obtain ⟨⟨⟨l, l', a⟩, j⟩, -, rfl⟩ := Finset.mem_image.1 hs
        exact (hS.table l l' a j).trans (by nlinarith)
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [unfoldLogHeightEq]
          have h1 := logBound_10 (F := F) (𝓑.m + 1)
          push_cast at h1
          have h2 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
          nlinarith
        · rw [Finset.mem_singleton.1 hs, unfoldLogHeightEq]
          have hNormLeX : ∀ j b, ht (V j b) ≤ (g + 1) * (1 + H) := by
            intro j b
            have hi : (b.2 : ℕ) ≤ g := by have := hS.cardBound_5 b.1; omega
            have e : V j b = valueImpl (q j) 𝓑.t ^ (b.2 : ℕ) * valueImpl (q j) (𝓑.dual b.1) :=
              valueIdentity_47 hV (q j) (cardLeOfAddLeRight j).1 (hDLtQ j b.1).1 _
            rw [e]
            have h1 := mulLeAdd_2 (valueImpl (q j) 𝓑.t ^ (b.2 : ℕ)) (valueImpl (q j) (𝓑.dual b.1))
            rw [powEqMul_3] at h1
            have hi' : ((b.2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
            have h2 := (cardLeOfAddLeRight j).2
            have h3 := (hDLtQ j b.1).2
            have h4 := valueNonneg_2 (valueImpl (q j) 𝓑.t)
            nlinarith
          refine (detLeCard_8 V hNormLeX).trans ?_
          have hc : (Fintype.card 𝓑.CardCarrier : ℝ) ≤ g := by exact_mod_cast hcard
          have hf : ((Fintype.card 𝓑.CardCarrier).factorial : ℝ) ≤ g.factorial := by
            exact_mod_cast Nat.factorial_le hcard
          have rEqZero : (0 : ℝ) < (Fintype.card 𝓑.CardCarrier).factorial := by positivity
          have hg0 : (0 : ℝ) ≤ g := by positivity
          rw [hHDvdAlgebraMap]
          push_cast
          have hA : (Fintype.card 𝓑.CardCarrier : ℝ) * ((g + 1) * (1 + H)) + 1 ≤
              ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
            have e1 : (Fintype.card 𝓑.CardCarrier : ℝ) * ((g + 1) * (1 + H)) ≤ g * ((g + 1) * (1 + H)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            have e3Impl : (g : ℝ) + 1 ≤ (2 * g + 1) ^ 2 := by nlinarith
            have e2 : (g : ℝ) * ((g + 1) * (1 + H)) ≤ g * (2 * g + 1) ^ 2 * (1 + H) := by
              have := mul_le_mul_of_nonneg_right e3Impl (by positivity : (0 : ℝ) ≤ g * (1 + H))
              nlinarith
            nlinarith
          have hB : (0 : ℝ) ≤ (Fintype.card 𝓑.CardCarrier : ℝ) * ((g + 1) * (1 + H)) + 1 := by positivity
          nlinarith [Nat.factorial_pos g]
    · obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
      rcases Finset.mem_union.1 hs with hs | hs
      · rcases Finset.mem_union.1 hs with hs | hs
        · rcases Finset.mem_insert.1 hs with rfl | hs
          · exact (cardLeOfAddLeRight j).2.trans (by nlinarith)
          · rw [Finset.mem_singleton.1 hs, unfoldLogHeightEq, hΔ]
            simp only
            rw [matrixDet_12, ← Polynomial.coe_evalRingHom, RingHom.map_det]
            have hNormLeX : ∀ l l', ht (((Polynomial.evalRingHom (valueImpl (q j) 𝓑.t)).mapMatrix
                (matrixInProof_406 𝓑.m 𝓑.table)) l l') ≤ ((2 * g + 1) * (2 * g + 1) : ℕ) * (1 + H) :=
              fun l l' => evalLeRange_3 hH (hd l l' 0) (hS.table l l' 0) (cardLeOfAddLeRight j).2
            refine (detLeCard_8 _ hNormLeX).trans ?_
            rw [Fintype.card_fin]
            have hc : ((𝓑.m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
            have hf : ((𝓑.m + 1).factorial : ℝ) ≤ g.factorial := by
              exact_mod_cast Nat.factorial_le hm
            have rEqZero : (0 : ℝ) < (𝓑.m + 1).factorial := by positivity
            rw [hHDvdAlgebraMap]
            push_cast at hc ⊢
            have hA : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 ≤
                ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
              have e1 : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) ≤
                  g * ((2 * g + 1) * (2 * g + 1) * (1 + H)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
              nlinarith
            have hB : (0 : ℝ) ≤ ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 := by
              positivity
            nlinarith [Nat.factorial_pos g]
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
          exact (hCoeffEqBy_2 j a).2.trans (by nlinarith)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
        rw [unfoldLogHeightEq]
        have heImpl : (e : ℝ) ≤ g := by
          have := Finset.mem_range.1 he
          exact_mod_cast (show e ≤ g by omega)
        have h1 := subLeLog ((e : ℕ) : F) (valueImpl (q j) 𝓑.t)
        have h2 := logBound_10 (F := F) e
        have h3 := (cardLeOfAddLeRight j).2
        have h4 := logLeOne
        nlinarith
  ·
    intro w hw hSEqRange
    have key : ∀ x ∈ S₀ ∪ S₁ ∪ S₂, w x ≤ 1 := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact hSEqRange x (Finset.mem_filter.2 ⟨hx, h0⟩)
    have hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1 := by
      intro l l' a j
      by_cases hj : j ≤ 2 * g
      · exact key _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨((l, l', a), j), Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_range.2 (by omega)⟩, rfl⟩)))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hd l l' a; omega), map_zero]
        exact zero_le_one
    have hm' : w ((𝓑.m + 1 : F))⁻¹ ≤ 1 :=
      key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    have elimNode : ∀ j x, x ∈ ({valueImpl (q j) 𝓑.t, (Δ (valueImpl (q j) 𝓑.t))⁻¹} ∪
        Finset.univ.image fun a => valueImpl (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.CardCarrier + 1)).image
            (fun e => (((e : ℕ) : F) - valueImpl (q j) 𝓑.t)⁻¹) → w x ≤ 1 := fun j x hx =>
      key x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩))
    have htwImpl : ∀ j, w (valueImpl (q j) 𝓑.t) ≤ 1 := fun j =>
      elimNode j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have tableInProof_17 : ∀ j, w (Δ (valueImpl (q j) 𝓑.t))⁻¹ ≤ 1 := fun j =>
      elimNode j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))
    have valueInProof_7 : ∀ j a, w (valueImpl (q j) (𝓑.ω a)) ≤ 1 := fun j a =>
      elimNode j _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)))
    refine ⟨fun j b k => (valueLeOne_2 hV 𝓑 y H (q j) (hP j) w hw hT hm' (htwImpl j) (valueInProof_7 j)
      (tableInProof_17 j) b k).2, htwImpl, fun j e he => ?_, ?_⟩
    · exact elimNode j _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e, Finset.mem_range.2 (by omega), rfl⟩))
    · exact key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))

end Corollaries.Curves
