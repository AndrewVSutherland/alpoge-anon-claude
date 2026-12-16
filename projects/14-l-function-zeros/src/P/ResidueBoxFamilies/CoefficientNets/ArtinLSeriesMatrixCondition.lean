module

public import P.ResidueBoxFamilies.CoefficientNets.RangeWittVector

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.CardFilterPiFinsetEqOfMemToNatEqTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies
open Finset

def ArtinLSeriesMatrixCondition {n : ℕ} (t : ℤ) (z : ZMod n) : Prop :=
  ¬(0 ≤ (z.val : ℤ) + t ∧ (z.val : ℤ) + t < n)

instance instDecidablePredInProof {n : ℕ} (t : ℤ) : DecidablePred (ArtinLSeriesMatrixCondition (n := n) t) :=
  fun z => inferInstanceAs (Decidable (¬(0 ≤ (z.val : ℤ) + t ∧ (z.val : ℤ) + t < n)))

theorem zModEqAdd_25 {n : ℕ} [NeZero n] (z : ZMod n) (t : ℤ)
    (h0 : 0 ≤ (z.val : ℤ) + t) (h1 : (z.val : ℤ) + t < n) :
    ((z + (t : ZMod n)).val : ℤ) = z.val + t := by
  have e : z + (t : ZMod n) = (((z.val : ℤ) + t : ℤ) : ZMod n) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem liftIdentity_45 {σ : Type} {n : σ → ℕ} [∀ α, NeZero (n α)] (Z : ∀ α, ZMod (n α))
    (x : σ → ℤ) (h : ∀ α, ¬ArtinLSeriesMatrixCondition (x α) (Z α)) : lift (zMod_23 Z x) = lift Z + x := by
  funext α
  have hα := not_not.1 (h α)
  exact zModEqAdd_25 (Z α) (x α) hα.1 hα.2

theorem univFilter_53 {n : ℕ} [NeZero n] (t : ℤ) :
    ((univ.filter (ArtinLSeriesMatrixCondition (n := n) t)).card : ℤ) ≤ |t| := by
  have hsub : (univ.filter (ArtinLSeriesMatrixCondition (n := n) t)).image (fun z : ZMod n => (z.val : ℤ)) ⊆
      Ico 0 (-t) ∪ Ico ((n : ℤ) - t) n := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    have hw : ArtinLSeriesMatrixCondition t z := (mem_filter.1 hz).2
    unfold ArtinLSeriesMatrixCondition at hw
    have h1 : ((z.val : ℕ) : ℤ) < n := by exact_mod_cast ZMod.val_lt z
    rw [mem_union, mem_Ico, mem_Ico]
    omega
  have hinj : Set.InjOn (fun z : ZMod n => (z.val : ℤ)) (univ.filter (ArtinLSeriesMatrixCondition (n := n) t)) :=
    fun a _ b _ h => ZMod.val_injective n (Nat.cast_injective h)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injOn hinj, Int.card_Ico, Int.card_Ico, sub_zero, sub_sub_cancel] at hc
  have hc' : ((univ.filter (ArtinLSeriesMatrixCondition (n := n) t)).card : ℤ) ≤ ((-t).toNat : ℤ) + (t.toNat : ℤ) := by
    exact_mod_cast hc
  rw [Int.toNat_eq_max, Int.toNat_eq_max] at hc'
  rcases abs_cases t with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp only [max_def] at hc' <;>
    split_ifs at hc' <;> linarith

theorem univIdentity_104 {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ} [∀ α, NeZero (n α)]
    (α : σ) (P : ZMod (n α) → Prop) [DecidablePred P] :
    (univ.filter fun Z : ∀ β, ZMod (n β) => P (Z α)).card * n α =
      (univ.filter P).card * Fintype.card (∀ β, ZMod (n β)) := by
  have hSLeUniv : ∀ a : ZMod (n α),
      (univ.filter fun Z : ∀ β, ZMod (n β) => Z α = a).card = ∏ b ∈ univ.erase α, n b := by
    intro a
    have := Fintype.card_filter_piFinset_eq_of_mem (fun β => (univ : Finset (ZMod (n β)))) α (mem_univ a)
    simpa [Fintype.piFinset_univ, ZMod.card] using this
  have hallImpl : (univ.filter fun Z : ∀ β, ZMod (n β) => P (Z α)).card =
      (univ.filter P).card * ∏ b ∈ univ.erase α, n b := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun Z : ∀ β, ZMod (n β) => P (Z α))
      (f := fun Z : ∀ β, ZMod (n β) => Z α) (t := univ.filter P) (by intro Z hZImpl; simpa using hZImpl)]
    rw [card_eq_sum_ones (univ.filter P), sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [one_mul, ← hSLeUniv z, filter_filter]
    congr 1
    ext Z
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hz, h⟩⟩
  rw [hallImpl, Fintype.card_pi]
  simp only [ZMod.card]
  rw [← mul_prod_erase univ n (mem_univ α)]
  ring

theorem univLeCard_27 {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ} [∀ α, NeZero (n α)]
    (α : σ) (t : ℤ) (c : ℝ) (hc : 0 ≤ c) (ht : |(t : ℝ)| * c ≤ n α) :
    ((univ.filter fun Z : ∀ β, ZMod (n β) => ArtinLSeriesMatrixCondition t (Z α)).card : ℝ) * c ≤
      Fintype.card (∀ β, ZMod (n β)) := by
  have h1 : ((univ.filter fun Z : ∀ β, ZMod (n β) => ArtinLSeriesMatrixCondition t (Z α)).card : ℝ) * n α =
      ((univ.filter (ArtinLSeriesMatrixCondition (n := n α) t)).card : ℝ) * Fintype.card (∀ β, ZMod (n β)) := by
    exact_mod_cast univIdentity_104 α (ArtinLSeriesMatrixCondition t)
  have h2 : ((univ.filter (ArtinLSeriesMatrixCondition (n := n α) t)).card : ℝ) ≤ |(t : ℝ)| := by
    exact_mod_cast univFilter_53 t
  have hn : (0 : ℝ) < n α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (n α))
  have hZImpl : (0 : ℝ) ≤ Fintype.card (∀ β, ZMod (n β)) := Nat.cast_nonneg _
  refine le_of_mul_le_mul_right ?_ hn
  calc ((univ.filter fun Z : ∀ β, ZMod (n β) => ArtinLSeriesMatrixCondition t (Z α)).card : ℝ) * c * n α
      = ((univ.filter fun Z : ∀ β, ZMod (n β) => ArtinLSeriesMatrixCondition t (Z α)).card : ℝ) * n α * c := by ring
    _ = ((univ.filter (ArtinLSeriesMatrixCondition (n := n α) t)).card : ℝ) * Fintype.card (∀ β, ZMod (n β)) * c := by
        rw [h1]
    _ ≤ |(t : ℝ)| * Fintype.card (∀ β, ZMod (n β)) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hZImpl) hc
    _ = (|(t : ℝ)| * c) * Fintype.card (∀ β, ZMod (n β)) := by ring
    _ ≤ n α * Fintype.card (∀ β, ZMod (n β)) := mul_le_mul_of_nonneg_right ht hZImpl
    _ = Fintype.card (∀ β, ZMod (n β)) * n α := by ring

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [Fintype Γ] in
theorem valueEqZero_1402 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) (h : ∀ α, ¬ArtinLSeriesMatrixCondition (T γ α) (p.1 α)) :
    InjectiveIffBijectiveBijectiveTheory.rangeWittVector v T p γ = 0 := by
  simp only [InjectiveIffBijectiveBijectiveTheory.rangeWittVector, liftIdentity_45 p.1 (T γ) h, InjectiveIffBijectiveBijectiveTheory.addIdentity_250]
  abel

theorem univLeCard_9 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        InjectiveIffBijectiveBijectiveTheory.rangeWittVector v T p.1 p.2 ≠ 0).card : ℝ) ≤
      sc.T ^ (-3 : ℝ) * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) := by
  classical
  have hbig : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hbig
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  set S := Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
    InjectiveIffBijectiveBijectiveTheory.rangeWittVector v T p.1 p.2 ≠ 0 with hS
  have hcover : S ⊆ (univ : Finset ((Φ × Fin (r + 1)) × Γ)).biUnion fun elimMono =>
      ((univ.filter fun Z : ∀ β, ZMod (q' β) => ArtinLSeriesMatrixCondition (T elimMono.2 elimMono.1) (Z elimMono.1)) ×ˢ
        (univ : Finset (∀ β, ZMod (q β)))) ×ˢ {elimMono.2} := by
    rintro ⟨⟨Z, A⟩, γ⟩ hp
    rw [hS, mem_filter] at hp
    obtain ⟨α, hα⟩ : ∃ α, ArtinLSeriesMatrixCondition (T γ α) (Z α) := by
      by_contra hn
      exact hp.2 (valueEqZero_1402 v T (Z, A) γ fun α hα => hn ⟨α, hα⟩)
    rw [mem_biUnion]
    refine ⟨(α, γ), mem_univ _, ?_⟩
    exact mem_product.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hα⟩, mem_univ _⟩, mem_singleton.2 rfl⟩
  have hcard : (S.card : ℝ) ≤ ∑ elimMono : (Φ × Fin (r + 1)) × Γ,
      ((univ.filter fun Z : ∀ β, ZMod (q' β) => ArtinLSeriesMatrixCondition (T elimMono.2 elimMono.1) (Z elimMono.1)).card : ℝ) *
        Fintype.card (∀ β, ZMod (q β)) := by
    have h := (card_le_card hcover).trans card_biUnion_le
    simp only [card_product, card_singleton, mul_one, card_univ] at h
    exact_mod_cast h
  have hsum : (S.card : ℝ) * sc.T ^ 4 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Fintype.card Γ *
      ((Fintype.card (∀ β, ZMod (q' β)) : ℝ) * Fintype.card (∀ β, ZMod (q β))) := by
    calc (S.card : ℝ) * sc.T ^ 4
        ≤ (∑ elimMono : (Φ × Fin (r + 1)) × Γ,
            ((univ.filter fun Z : ∀ β, ZMod (q' β) => ArtinLSeriesMatrixCondition (T elimMono.2 elimMono.1) (Z elimMono.1)).card : ℝ) *
              Fintype.card (∀ β, ZMod (q β))) * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ elimMono : (Φ × Fin (r + 1)) × Γ,
            ((univ.filter fun Z : ∀ β, ZMod (q' β) => ArtinLSeriesMatrixCondition (T elimMono.2 elimMono.1) (Z elimMono.1)).card : ℝ) *
              sc.T ^ 4 * Fintype.card (∀ β, ZMod (q β)) := by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ toNatEqMax_3 : (Φ × Fin (r + 1)) × Γ,
            (Fintype.card (∀ β, ZMod (q' β)) : ℝ) * Fintype.card (∀ β, ZMod (q β)) :=
          sum_le_sum fun elimMono _ => mul_le_mul_of_nonneg_right
            (univLeCard_27 elimMono.1 (T elimMono.2 elimMono.1) _ (by positivity) (by exact_mod_cast hT elimMono.2 elimMono.1))
            (by positivity)
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast
          ring
  have hN : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T :=
    hnm.trans (by simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num))
  have e : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e, Fintype.card_prod]
  push_cast
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hT0Impl
  calc (S.card : ℝ) * sc.T ^ 3 * sc.T = (S.card : ℝ) * sc.T ^ 4 := by ring
    _ ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Fintype.card Γ *
      ((Fintype.card (∀ β, ZMod (q' β)) : ℝ) * Fintype.card (∀ β, ZMod (q β))) := hsum
    _ ≤ sc.T * Fintype.card Γ *
      ((Fintype.card (∀ β, ZMod (q' β)) : ℝ) * Fintype.card (∀ β, ZMod (q β))) := by gcongr
    _ = _ := by ring

theorem logLePow_33 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ)) :
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        InjectiveIffBijectiveBijectiveTheory.rangeWittVector v T p.1 p.2).card) ≤ sc.T ^ (1 / 2 : ℝ) := by
  have hbig : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hbig
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  set s := Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
    InjectiveIffBijectiveBijectiveTheory.rangeWittVector v T p.1 p.2 with hs
  have hsle : s.card ≤ Fintype.card (((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ) :=
    card_image_le.trans_eq card_univ
  have h2 : 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 100)
      (((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hbig : (2 : ℝ) ^ 100 ≤ sc.T) (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rwa [show ((2 : ℝ) ^ 100) ^ (1 / 100 : ℝ) = 2 by
      rw [show (1 / 100 : ℝ) = ((100 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h
  have hExpBound_9 : 2 * sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have hsplit : sc.T ^ (1 / 2 : ℝ) = sc.T ^ (1 / 100 : ℝ) * sc.T ^ (49 / 100 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]
      norm_num
    rw [hsplit]
    have h3 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (49 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ))]
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have hValueNonneg_44 : 0 < Fintype.card Γ := by
      obtain ⟨x, hx⟩ := card_pos.1 hpos
      obtain ⟨p, -, -⟩ := mem_image.1 hx
      exact Fintype.card_pos_iff.2 ⟨p.2⟩
    have hCastPosIdentity_2 : (∏ α, (q' α : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun α _ => by exact_mod_cast NeZero.ne (q' α)
    have hq0Impl : (∏ α, (q α : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun α _ => by exact_mod_cast NeZero.ne (q α)
    calc Real.log s.card
        ≤ Real.log (Fintype.card (((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ)) :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hsle)
      _ = Real.log (∏ α, (q' α : ℝ)) + Real.log (∏ α, (q α : ℝ)) + Real.log (Fintype.card Γ) := by
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
          simp only [ZMod.card]
          push_cast
          rw [Real.log_mul (mul_ne_zero hCastPosIdentity_2 hq0Impl) (by exact_mod_cast hValueNonneg_44.ne'), Real.log_mul hCastPosIdentity_2 hq0Impl]
      _ ≤ sc.T ^ (1 / 2 : ℝ) := by linarith

end ArtinLSeries.ShiftedCoefficientFamilies.CardFilterPiFinsetEqOfMemToNatEqTheory
