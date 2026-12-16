module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants Function
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (NumberFieldPlaceCondition)

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have hNeInProof : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [hNeInProof]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : X.CardNatAbsCondition g) (hg : g ≤ g') : X.CardNatAbsCondition g' := by
  unfold EtaleCoordinates.CardNatAbsCondition at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize (h.size.1 j) hg,
    fun l => algOfSize (h.size.2.1 l) hg, fun i => algOfSize (h.size.2.2 i) hg⟩

private theorem mulLeMulOfNonnegRight_2 {X : EtaleCoordinates} {g g' : ℕ} {J : ℝ} (h : X.EtaleCoordinatesCondition_2 g J) (hg : g ≤ g')
    (hJImpl : 0 ≤ J) : X.EtaleCoordinatesCondition_2 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJImpl
  unfold EtaleCoordinates.EtaleCoordinatesCondition_2 at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem unfoldInProof_2 {X : EtaleCoordinates} {g g' : ℕ} {Φ : Finset X.K} (h : X.CharZeroCondition_2 g Φ)
    (hg : g ≤ g') : X.CharZeroCondition_2 g' Φ := by
  unfold EtaleCoordinates.CharZeroCondition_2 FormsNcardCondition at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => algOfSize (h.1.2 x hx) hg⟩, h.2⟩

private theorem arithmeticInProof_55 {X : EtaleCoordinates} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.LinearIndependentCondition g v) (hg : g ≤ g') : X.LinearIndependentCondition g' v := by
  unfold EtaleCoordinates.LinearIndependentCondition at h ⊢
  exact ⟨h.1, h.2.1, fun a i => algOfSize (h.2.2 a i) hg⟩

private theorem unfoldEtaleCoordinates (X : EtaleCoordinates) {g : ℕ} (hg : 1 ≤ g) : X.LinearIndependentCondition g X.D := by
  unfold EtaleCoordinates.LinearIndependentCondition
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact algOfSize_5 _ hg
    · exact algOfSize_2 _ hg

private theorem supportEqSum_4 (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem sumBound_103 {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have hasCompactSupportInProof_5 : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have hSupportEqUnion : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have hSupportEqUnion_2 : (support fun w => B w + g w + e w + p w).Finite :=
    (hSupportEqUnion.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib hSupportEqUnion hp]
  exact finsum_le_finsum hasCompactSupportInProof_5 hSupportEqUnion_2 h

theorem liftCondition_152 : LiftCondition_10 := by
  intro hGHsize place G G' hL val volume mulIdentity_31 gate quot X E Φ r g v J hTypeInProof_9 hΦ hvImpl
    ⟨b, t, hbrImpl, ht, htsImpl, hvt⟩
  have hG := hL.1
  have hJImpl : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', iffInProof_2, -⟩ := hTypeInProof_9.2.2
    exact le_trans (by exact_mod_cast (hG.powLeSize le_rfl hg').trans (hL.2 g')) iffInProof_2.1
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJImpl
  have hle2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hle3 : G g ≤ G (G g) := (hG.valuationStrictBound_2 _).le
  have hByIdentity_204 : X.DisjointSubgroupEquivCondition G (G (G g)) J :=
    hGHsize G G' X g (G (G g)) 2 J hG (hle2.trans hle3) le_rfl
      (fun b _ => (hG.powLeSize (by norm_num) le_rfl).trans (hL.2 b)) hTypeInProof_9
  have hFinsumAddDistrib := (val X (G (G g)) J).1 hByIdentity_204
  have hSizeDimIdentity_2 : X.IntermediateFieldValMaskMaskData (G g) (G (G g)) J := by
    unfold EtaleCoordinates.IntermediateFieldValMaskMaskData at hFinsumAddDistrib ⊢
    exact ⟨sizeBound_2 hTypeInProof_9.1 hle2, mulLeMulOfNonnegRight_2 hTypeInProof_9.2.1 hle2 hJ0Impl, hFinsumAddDistrib.2.2.1, hFinsumAddDistrib.2.2.2⟩
  have hLeTransIdentity_5 : 1 ≤ G g := le_trans (by omega) (hG.addBound_4 g)
  obtain ⟨D, finrankInProof_22, hLawsIdentity⟩ := (mulIdentity_31 X g hTypeInProof_9.1).2 b t htsImpl ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J hSizeDimIdentity_2 (unfoldInProof_2 hΦ hle2) hbrImpl ht
    (fun k => algOfSize (htsImpl k) hle2) finrankInProof_22 hLawsIdentity (arithmeticInProof_55 hvImpl hle2) hvt
  choose τ inlInProof_57 hτ hAddEqLeTrans using hloc
  obtain ⟨hVolumeNeTop, hLogBound_57⟩ := gate X b (G (G g)) t D J τ hByIdentity_204 ht
    (fun k => algOfSize (htsImpl k) (hle2.trans hle3)) finrankInProof_22 fun w => ⟨inlInProof_57 w, hτ w⟩
  have castAddCard_2 := unfoldInProof_2 hΦ hle2
  have hVolumeIdentity_3 := volume X E Φ (G g) (Fin X.s) X.D J hSizeDimIdentity_2 castAddCard_2 (unfoldEtaleCoordinates X hLeTransIdentity_5)
  have hVolumeIdentity_4 := volume X E Φ (G g) (Fin r) v J hSizeDimIdentity_2 castAddCard_2 (arithmeticInProof_55 hvImpl hle2)
  obtain ⟨hPlace_21, hPlace_20, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, hFinsumAddDistrib_2⟩ := supportEqSum_4 (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, hLogInProof_28⟩ := supportEqSum_4 0 E fun q => Real.log (q : ℕ)
  have hptImpl : ∀ w, Real.log (X.matrixDet_6 E Φ X.D w) + Real.log (elimPadicNorm w Δ) ≤
      Real.log (X.matrixDet_6 E Φ v w) + logElim X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := hAddEqLeTrans w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := sumBound_103 hptImpl hVolumeIdentity_3.2.1 hVolumeIdentity_4.2.1 hPlace_21 hVolumeNeTop he hp
  rw [hFinsumAddDistrib_2, hLogInProof_28, hPlace_20, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.add_memInProof a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.mulLeMax (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.mulLeMax d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hLogBound : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) hJImpl
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left hJ0Impl (by positivity) hLogBound
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold EtaleCoordinates.integralIdentityCoeffIdentity EtaleCoordinates.integralIdentity
  rw [eNNRealLeMetric]
  linarith

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
