import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
private theorem coeffEqZero_106 (P : PlaceImpl k F) (z f : F) {i : ℤ} (hi : i < P.valuationIdentity f) :
    (P.powerSeriesExpand z f).coeff i = 0 := by
  unfold PlaceImpl.powerSeriesExpand
  split_ifs with h
  · show P.aevalEqZero_4 z i f = 0
    unfold PlaceImpl.aevalEqZero_4
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem coeffNeZero_32 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.powerSeriesExpand z f) {u : F} (hu : u ≠ 0)
    (h0 : P.valuationIdentity u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.valuationIdentity v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v hvImpl hNeInProof
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr hNeInProof
    rw [hφ] at this hlt
    rw [coeffEqZero_106 P z v (by rw [hvImpl]; exact hlt)] at this
    exact this rfl
  have hprodImpl : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at hprodImpl; exact zero_ne_one hprodImpl
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at hprodImpl; exact zero_ne_one hprodImpl
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.orderIdentity hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [hprodImpl, HahnSeries.order_one] at h4
  omega

private theorem existsAlgebraMap_9 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hH : PlaceValuationIdentityCondition_7) (hP : PlaceValuationIdentityCondition_5) (P : PlaceImpl k F) {f : F} (hf : P.oneLeFinrank 0 f) :
    ∃ c : k, P.oneLeFinrank 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.aevalIff_4 (P.evalIdentity_6 hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.valuationIdentity (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.subEqAddNeg hM hA hf (P.algebraMapInProof_4 hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply coeffNeZero_32 hM P P.aevalIff_4 φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem placeInProof_12 (hZImpl : PlaceValuationIdentityCondition_6) (a : F) :
    {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [PlaceImpl.oneLeFinrank, ha]
  · refine (hZImpl k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, PlaceImpl.oneLeFinrank, not_or, not_le] at hP ⊢
    omega

private def submoduleRatFunc_2 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.valuationIdentity h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h0Impl, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 h0Impl,
      by rw [hM k F P h h' h0 h0Impl, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h0Impl, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 h0Impl, by rw [hM k F P h h' h0 h0Impl, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 h0Impl]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.valuationIdentityIffExp hM, by rw [div_one]⟩

private theorem valuationIdentityIff_11 {hM : PlaceValuationIdentityCondition_2} {P : PlaceImpl k F} {B : Subalgebra k F} {f : F} :
    f ∈ submoduleRatFunc_2 hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.valuationIdentity h = 0 ∧ f = g / h := Iff.rfl

private def AlgebraMapCondition_28 (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [IrreducibleSubmoduleCondition k F] in
private theorem AlgebraMapCondition_28.const (L : Subalgebra k F) (s : F) (κ : k) :
    AlgebraMapCondition_28 L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [IrreducibleSubmoduleCondition k F] in
private theorem AlgebraMapCondition_28.add {L : Subalgebra k F} {s f g : F} (hf : AlgebraMapCondition_28 L s f)
    (hg : AlgebraMapCondition_28 L s g) : AlgebraMapCondition_28 L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [IrreducibleSubmoduleCondition k F] in
private theorem AlgebraMapCondition_28.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : AlgebraMapCondition_28 L s f)
    (hg : AlgebraMapCondition_28 L s g) : AlgebraMapCondition_28 L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem valuationIdentityDivisibility (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (P : PlaceImpl k F) {x y s : F} {c b : k} (hx : P.oneLeFinrank 0 x) (hy : P.oneLeFinrank 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.oneLeFinrank 1 s) (hs0 : s ≠ 0)
    (hyb : P.oneLeFinrank 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.valuationIdentity h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (hd0Impl : (derivative p).eval y ≠ 0)
    (hd : P.valuationIdentity ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (rEqZero : f ≠ 0) : P.valuationIdentity s ∣ P.valuationIdentity f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := submoduleRatFunc_2 hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hyBImpl : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have integerInProof_17 : ∀ g ∈ B, P.oneLeFinrank 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.algebraMapInProof_4 hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.algebraMapInProof_3 hM ha hb
  have indepInProof_39 : ∀ g ∈ L, P.oneLeFinrank 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := valuationIdentityIff_11.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.valuationIdentityIdentity_2 hM hg0 h0, ho, sub_zero]; exact (integerInProof_17 g' hg').resolve_left hg0)
  have hAlgebraMapIdentity_8 : ∀ g ∈ B, g ∈ L := fun g hg =>
    valuationIdentityIff_11.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.valuationIdentityIffExp hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.valuationIdentity g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 evalEvalInProof_15
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := valuationIdentityIff_11.mp hg
    have hDivNeZeroDistinct : g' ≠ 0 := by rintro rfl; simp at hg0
    refine valuationIdentityIff_11.mpr ⟨h, hh, g', hg', hDivNeZeroDistinct, ?_, by rw [inv_div]⟩
    rw [P.valuationIdentityIdentity_2 hM hDivNeZeroDistinct h0, ho, sub_zero] at evalEvalInProof_15
    exact evalEvalInProof_15
  have hsL : s ∈ L := hAlgebraMapIdentity_8 s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have hValuationIdentity : ∀ g h, AlgebraMapCondition_28 L s g → AlgebraMapCondition_28 L s h → h ∈ L → h ≠ 0 → P.valuationIdentity h = 0 →
      AlgebraMapCondition_28 L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ hLogEqMulNonneg_2 listHeightLog hAddNonneg_2
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at listHeightLog hAddNonneg_2
      rcases P.algebraMapInProof_3 hM hs1 (indepInProof_39 h₁ hh₁) with h | h
      · exact listHeightLog h
      · omega
    have hAlgebraMapNeRoot_6 : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ hLogEqMulNonneg_2 listHeightLog hAddNonneg_2)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have hmult : ∀ g, AlgebraMapCondition_28 L s g → P.oneLeFinrank 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.oneLeFinrank 1 (algebraMap k F κ) := by
      have := P.subEqAddNeg hM hA hg (by simpa using P.algebraMapInProof_3 hM hs1 (indepInProof_39 g₁ hg₁))
      simpa using this
    rw [P.cEqZero_2 hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : AlgebraMapCondition_28 L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), AlgebraMapCondition_28 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact AlgebraMapCondition_28.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have hAlgebraMapLeT : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact valuationIdentityIff_11.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have hCNotMemAdjoin : ∀ n, AlgebraMapCondition_28 L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact hValuationIdentity g h (hX g hg) (hX h hh) (hAlgebraMapIdentity_8 h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, hAlgebraMapLeT n⟩, rfl⟩)
  have hkeyImpl : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set periodPairDerivWeierstrassP : L := ⟨y, hAlgebraMapIdentity_8 y hyBImpl⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have hdivImpl : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have hE1 : q.eval periodPairDerivWeierstrassP = q.eval bL + (periodPairDerivWeierstrassP - bL) * N.eval periodPairDerivWeierstrassP := by
    conv_lhs => rw [hdivImpl]
    simp
  have hE2Impl : (derivative q).eval periodPairDerivWeierstrassP = N.eval periodPairDerivWeierstrassP + (periodPairDerivWeierstrassP - bL) * (derivative N).eval periodPairDerivWeierstrassP := by
    conv_lhs => rw [hdivImpl]
    simp [derivative_mul]
  have nonnegativeGt : algebraMap L F periodPairDerivWeierstrassP = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have hqyImpl : algebraMap L F (q.eval periodPairDerivWeierstrassP) = 0 := by rw [hkeyImpl, hq, nonnegativeGt, hpy]
  have hNatDegreeStrictBound : algebraMap L F ((derivative q).eval periodPairDerivWeierstrassP) = (derivative p).eval y := by
    rw [hkeyImpl, ← Polynomial.derivative_map, hq, nonnegativeGt]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval periodPairDerivWeierstrassP) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval periodPairDerivWeierstrassP) with hn₁
  have hEvalIdentity_68 : n₀ ∈ L := (N.eval periodPairDerivWeierstrassP).2
  have hDerivativeIdentity_27 : n₁ ∈ L := ((derivative N).eval periodPairDerivWeierstrassP).2
  have hF1Impl : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← hqyImpl, hE1, map_add, map_mul, map_sub, nonnegativeGt, hbF]
  have hMap_2 : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← hNatDegreeStrictBound, hE2Impl, map_add, map_mul, map_sub, nonnegativeGt, hbF]
  have hABound_2 : AlgebraMapCondition_28 L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, hkeyImpl, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (AlgebraMapCondition_28 L s) (fun a b ha hb => ha.add hb)
      (by simpa using AlgebraMapCondition_28.const L s 0) fun i _ => (hCNotMemAdjoin i).mul hsL ?_
    rw [← map_pow]
    exact AlgebraMapCondition_28.const L s _
  have hValuationIdentityDistinct_3 : n₀ ≠ 0 ∧ P.valuationIdentity n₀ = 0 := by
    by_contra hcon
    have h1 : P.oneLeFinrank 1 n₀ := by
      rcases indepInProof_39 n₀ hEvalIdentity_68 with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.oneLeFinrank 1 ((derivative p).eval y) := by
      rw [hMap_2]
      exact hA k F P 1 _ _ h1 (by simpa using P.algebraMapInProof_3 hM hyb (indepInProof_39 n₁ hDerivativeIdentity_27))
    rcases h2 with h | h
    · exact hd0Impl h
    · omega
  have hr1 : P.oneLeFinrank 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -hF1Impl
    rw [this]
    exact P.unfoldMapNeg hM (by simpa using P.algebraMapInProof_3 hM hyb (indepInProof_39 n₀ hEvalIdentity_68))
  obtain ⟨w, hValuePos_33, hw⟩ := hmult r hABound_2 hr1
  have hyA : AlgebraMapCondition_28 L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem hValuePos_33 (hinv n₀ hEvalIdentity_68 hValuationIdentityDistinct_3.1 hValuationIdentityDistinct_3.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -hF1Impl - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ hValuationIdentityDistinct_3.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, AlgebraMapCondition_28 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact AlgebraMapCondition_28.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have locInProof_63 : ∀ g ∈ L, AlgebraMapCondition_28 L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := valuationIdentityIff_11.mp hg
    exact hValuationIdentity g' h (hBA g' hg') (hBA h hh) (hAlgebraMapIdentity_8 h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.valuationIdentity g = n → P.valuationIdentity s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hGLeSize hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := hmult g (locInProof_63 g hGLeSize) (Or.inr (by omega))
      have hPolynomialDistinct_7 : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have hordImpl := hM k F P s g₁ hs0 hPolynomialDistinct_7
      have hpos := (indepInProof_39 g₁ hg₁).resolve_left hPolynomialDistinct_7
      have hs := hs1.resolve_left hs0
      have := ih (P.valuationIdentity g₁).toNat (by omega) g₁ hg₁ hPolynomialDistinct_7 (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, hordImpl]
      exact dvd_add dvd_rfl this
  have hpos := (integerInProof_17 f hf).resolve_left rEqZero
  have := hdvd (P.valuationIdentity f).toNat f (hAlgebraMapIdentity_8 f hf) rEqZero (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem hxdefAlgebraMap : DerivationConditionPlaceCondition_2 := by
  intro hZImpl hdInProof hWittVectorGt hMonoIdentity_2 _ hM hA hC hR hP k F _ _ _ _ Φ
  have hPolynomialMembership : IrreducibleSubmoduleCondition k F := inferInstance
  have := hPolynomialMembership.charZeroInProof
  set x := Φ.x with hxdef
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← hxdef, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (hdInProof k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with hSpanIdentity
  have hpy : p.eval y = 0 := by
    rw [hSpanIdentity, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hd0Impl : (derivative p).eval y ≠ 0 := by
    rw [hSpanIdentity, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have hcoefImpl : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [hSpanIdentity, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose constInProof hCoeffLeN hN hhN inlInr hNe using hcoefImpl
  have hfin : ({P : PlaceImpl k F | ¬ P.oneLeFinrank 0 x} ∪ {P | ¬ P.oneLeFinrank 0 y} ∪
      {P | P.valuationIdentity ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : PlaceImpl k F | P.valuationIdentity (hN n) ≠ 0}).Finite :=
    (((placeInProof_12 hZImpl x).union (placeInProof_12 hZImpl y)).union
      (hZImpl k F _ hd0Impl)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => hZImpl k F (hN n) (inlInr n))
  refine hfin.subset fun P hsupp => ?_
  by_contra hUnivGtGood
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at hUnivGtGood
  obtain ⟨⟨⟨hxP, hyP⟩, hdP⟩, wittVector_115⟩ := hUnivGtGood
  apply hsupp
  obtain ⟨c, hc⟩ := existsAlgebraMap_9 hM hA hC hMonoIdentity_2 hP P hxP
  obtain ⟨b, hb⟩ := existsAlgebraMap_9 hM hA hC hMonoIdentity_2 hP P hyP
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hCoeffIdentity_4 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.valuationIdentity h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨constInProof n, hCoeffLeN n, hN n, hhN n, inlInr n, wittVector_115 n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.valuationIdentityIffExp hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.valuationIdentity (x - algebraMap k F c) ∣ P.valuationIdentity f := fun f hf rEqZero =>
    valuationIdentityDivisibility hM hA hC P hxP hyP (by ring) hc hs0 hb p hCoeffIdentity_4 hpy hd0Impl hdP hf rEqZero
  have hz := P.evalIdentity_6 hP
  have hz0Impl := P.aevalIffNeZero hP
  obtain ⟨r, hr, t, ht, hrtImpl⟩ := hgen P.aevalIff_4
  have ht0Impl : t ≠ 0 := by rintro rfl; rw [div_zero] at hrtImpl; exact hz0Impl hrtImpl
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at hrtImpl; exact hz0Impl hrtImpl
  have he1 : P.valuationIdentity (x - algebraMap k F c) = 1 := by
    have hd : P.valuationIdentity (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, hrtImpl, P.valuationIdentityIdentity_2 hM hr0 ht0Impl]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht ht0Impl)
    have hpos : 0 ≤ P.valuationIdentity (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have hb0Impl : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((hWittVectorGt k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (hb0Impl Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have hLogLeR_2 : P.aevalIff_4 ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.oneLeFinrank 0 (Φ.D P.aevalIff_4) := (hR k F P _).mp (hpres _ hLogLeR_2)
  show -(P.valuationIdentity (Φ.D P.aevalIff_4)) = 0
  by_cases hD0 : Φ.D P.aevalIff_4 = 0
  · rw [hD0, P.valuationEqWithZero, neg_zero]
  set E := (Φ.D P.aevalIff_4)⁻¹ • Φ.D with hE
  have hEqInProof_43 : E P.aevalIff_4 = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have hEx : E x = (Φ.D P.aevalIff_4)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, hxdef, Φ.hD, mul_one]
  have hHh_4 : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((hWittVectorGt k F P _ (E.restrictScalars ℤ) 0 hz (hb0Impl E)).1.mpr
      (by simp [hEqInProof_43])) f hf
  have hinv : P.oneLeFinrank 0 (Φ.D P.aevalIff_4)⁻¹ := by
    rw [← hEx]
    exact (hR k F P _).mp (hHh_4 x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.orderIdentity hM hD0] at h2
  omega

end Arithmetic.FunctionFieldCurves
