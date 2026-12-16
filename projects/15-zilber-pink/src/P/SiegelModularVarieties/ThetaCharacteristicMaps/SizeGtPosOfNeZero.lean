import P.SiegelModularVarieties.ThetaCharacteristicMaps.BijOn
import P.SiegelModularVarieties.ThetaCharacteristicMaps.CanonicalHeights
import P.SiegelModularVarieties.ThetaCharacteristicMaps.MvPolynomialCarrier

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SchemeSettingImpl
open Arithmetic.AbelianHeights Matrix Complex

variable {g M : ℕ}

theorem mulIff_55 (hM : 0 < M) (a : ℤ) (c : ℕ) :
    (2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ M ∣ 4 * c ∧ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2 := by
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, 4 * c = M * t → ((2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2) := by
    intro t ht
    have h1 : 4 * (c : ℤ) - M * a = M * (t - a) := by
      have : (4 * c : ℤ) = M * t := by exact_mod_cast ht
      rw [this]; ring
    rw [h1, ht, Nat.mul_div_cancel_left _ hM, mul_comm (2 : ℤ), mul_dvd_mul_iff_left hz]
    omega
  constructor
  · intro h
    have hd : M ∣ 4 * c := by
      obtain ⟨r, hr⟩ := h
      exact Int.natCast_dvd_natCast.1 ⟨a + 2 * r, by push_cast; linear_combination hr⟩
    obtain ⟨t, ht⟩ := hd
    exact ⟨⟨t, ht⟩, (key t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    exact (key t ht).2 h

theorem iffToNatMulIff (hM : 0 < M) (T : Finset (toLexInProof g M)) : BijOnCondition_2 T ↔ GaloisOrbitLemmas.CardSubalgebraCondition T := by
  classical
  constructor
  · intro h
    refine ⟨cardEqPow_5 h, fun a => ?_⟩
    obtain ⟨c, hc, e⟩ := h.2.2.2 (show (fun i => (a i % 2).toNat) ∈ {e : idealMvPowerSeries_2 g → ℕ | ∀ i, e i < 2} from
      fun i => by show (a i % 2).toNat < 2; omega)
    refine ⟨c, hc, fun i => (mulIff_55 hM _ _).2 ⟨h.1 c hc i, ?_⟩⟩
    have : 4 * (c i : ℕ) / M % 2 = (a i % 2).toNat := congrFun e i
    rw [this]; omega
  · rintro ⟨hc, h⟩
    choose s hs hclImpl using fun e : idealMvPowerSeries_2 g → Fin 2 => h fun i => ((e i : ℕ) : ℤ)
    have h1 : ∀ e i, M ∣ 4 * (s e i : ℕ) := fun e i => ((mulIff_55 hM _ _).1 (hclImpl e i)).1
    have h2 : ∀ e i, 4 * (s e i : ℕ) / M % 2 = e i := fun e i => by
      have : ((4 * (s e i : ℕ) / M % 2 : ℕ) : ℤ) = ((e i : ℕ) : ℤ) % 2 := ((mulIff_55 hM _ _).1 (hclImpl e i)).2
      have := (e i).2
      omega
    have hinj : Function.Injective s := fun e e' he => funext fun i => Fin.ext (by rw [← h2, ← h2, he])
    have himgImpl : Finset.univ.image s = T := by
      refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) ?_
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hs e
      · rw [Finset.card_image_of_injective _ hinj, hc]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
        rw [pow_add, ← mul_pow]; rfl
    have hsurj : ∀ c ∈ T, ∃ e, s e = c := fun c hc' => by
      rw [← himgImpl] at hc'
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hc'
      exact ⟨e, he⟩
    refine ⟨fun c hc' => ?_, fun c _ i => Nat.mod_lt _ two_pos, fun c hc' d hd hcd => ?_, fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      exact h1 e
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      obtain ⟨e', rfl⟩ := hsurj d hd
      rw [show e = e' from funext fun i => Fin.ext (by rw [← h2, ← h2]; exact congrFun hcd i)]
    · exact ⟨s fun i => ⟨e i, he i⟩, hs _, funext fun i => h2 _ i⟩

theorem bijOnInProof (hA : submoduleMatrix_10) : GaloisOrbitLemmas.NumberFieldSubalgebraCondition_3 := fun g =>
  let ⟨M₀, h0, h⟩ := bijOnInProof_2 hA g
  ⟨M₀, h0, fun M hM d => ⟨_, h M hM d, fun T => univFilterIff.trans (iffToNatMulIff hM T)⟩⟩

theorem spanBoundEqIntermediateField [NeZero M] {τ : Pt g} (hτ : τ.IsSymm) (i : toLexInProof g M) :
    ∃ n : ℕ, spanBound M τ i = ex (1 / (8 * M ^ 2)) ^ n * ExplicitAbelianVarieties.intermediateFieldInProof_3 M τ (subMemSubmodule i) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨4 * (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) + ∑ j, ((subMemSubmodule i).1 j : ℕ) * ((subMemSubmodule i).2 j : ℕ)), ?_⟩
  rw [spanBoundIdentity_2, expInProof, HomBindEvenIffTwoDvdTheory.aevalIdentityIdentity_70 hτ, ExplicitAbelianVarieties.intermediateFieldInProof_3, ThetaCharacteristics.K.intermediateFieldInProof, HomBindEvenIffTwoDvdTheory.addIdentity_468,
    HomBindEvenIffTwoDvdTheory.arithmeticAbelianHeights_186, zero_add, zero_add, ← mul_assoc, ← mul_assoc, subringIdentity, ex, ex, ThetaCharacteristics.K.ex, ThetaCharacteristics.K.ex,
    ← exp_nat_mul, ← exp_add, ← exp_add, dotProduct_add]
  have e : HomBindEvenIffTwoDvdTheory.arithmeticAbelianHeights_95 M (subMemSubmodule i) ⬝ᵥ HomBindEvenIffTwoDvdTheory.arithmeticAbelianHeights_44 M (subMemSubmodule i) =
      ((∑ j, ((subMemSubmodule i).1 j : ℕ) * ((subMemSubmodule i).2 j : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [HomBindEvenIffTwoDvdTheory.arithmeticAbelianHeights_95, HomBindEvenIffTwoDvdTheory.arithmeticAbelianHeights_44]; field_simp
  rw [e]
  generalize (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) : ℕ) = S
  generalize (∑ j, ((subMemSubmodule i).1 j : ℕ) * ((subMemSubmodule i).2 j : ℕ) : ℕ) = R
  congr 2
  push_cast; field_simp; ring

theorem sizeGtPosOfNeZero : GaloisOrbitLemmas.NumberFieldSubalgebraCondition := by
  intro g
  obtain ⟨M₀, B, h0, -, h⟩ := PosDefIsUnitTheory.sizeGt_3 g
  refine ⟨M₀, Nat.pos_of_ne_zero h0, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨A, hA⟩ := h M hM.ne' hd
  refine ⟨A, B, fun τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  choose n hn using fun i => spanBoundEqIntermediateField (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← powEqMul_4]
    refine Eq.trans ?_ (mulEqPow 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (subMemSubmodule.symm c) / ζ ^ n (subMemSubmodule.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ThetaCharacteristics.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, spanBound M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := subMemSubmodule.surjective c
      have h1 : algebraMap k ℂ (y i) = spanBound M τ i / spanBound M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := valueNeZero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : CharZeroDerivationRankGermData g M => y (subMemSubmodule.symm c) / ζ ^ n (subMemSubmodule.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (subMemSubmodule (g := g) (M := M)).symm y]
    refine ExplicitAbelianVarieties.logHeightIdentity_2 fun v c => ?_
    have hvImpl : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, hvImpl, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

end SiegelModularVarieties.SchemeSettingImpl
