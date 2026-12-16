import Mathlib
import P.IntegralShimuraModels.IntegralExpansions.RIsIntegralElem

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.IntegralExpansions
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

variable {κ : Type} [Field κ]

theorem isUnitInProof_93 {M : Type} [CommMonoid M] (a b : M) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

def subringInProof_439 (B : Subring κ) (P : Ideal B) (hP : P.IsPrime) : Subring κ where
  carrier := {q | ∃ s : B, s ∉ P ∧ q * s ∈ B}
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : a * b * ((s * t : B) : κ) = (a * s) * (b * t) := by push_cast; ring
    rw [e]; exact B.mul_mem ha hb
  one_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.one_mem⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : (a + b) * ((s * t : B) : κ) = (a * s) * t + (b * t) * s := by push_cast; ring
    rw [e]; exact B.add_mem (B.mul_mem ha t.2) (B.mul_mem hb s.2)
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.zero_mem⟩
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [neg_mul]; exact B.neg_mem ha⟩

section
variable {B : Subring κ} {P : Ideal B} {hP : P.IsPrime}

theorem subringIffMul_2 {q : κ} : q ∈ subringInProof_439 B P hP ↔ ∃ s : B, s ∉ P ∧ q * s ∈ B := Iff.rfl

theorem valueNeZero_597 {s : B} (hs : s ∉ P) : (s : κ) ≠ 0 := by
  intro h; apply hs; have : s = 0 := Subtype.ext h; rw [this]; exact P.zero_mem

theorem bLeSubring_3 : B ≤ subringInProof_439 B P hP := fun q hq =>
  ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using hq⟩

theorem subringMembership_79 {s : B} (hs : s ∉ P) : (s : κ)⁻¹ ∈ subringInProof_439 B P hP :=
  ⟨s, hs, by rw [inv_mul_cancel₀ (valueNeZero_597 hs)]; exact B.one_mem⟩

theorem isUnitIffSubring (q : subringInProof_439 B P hP) : IsUnit q ↔ (q : κ) ≠ 0 ∧ (q : κ)⁻¹ ∈ subringInProof_439 B P hP := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : subringInProof_439 B P hP) : κ) * ((↑u⁻¹ : subringInProof_439 B P hP) : κ) = 1 := by
      first
        | (rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one])
        | exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact (↑u⁻¹ : subringInProof_439 B P hP).2
  · rintro ⟨h0, hi⟩
    exact isUnitInProof_93 q ⟨_, hi⟩ (Subtype.ext (by
      show (q : κ) * (q : κ)⁻¹ = 1
      exact mul_inv_cancel₀ h0))

theorem isLocalRingSubring_3 : IsLocalRing (subringInProof_439 B P hP) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => ?_
  obtain ⟨s, hs, hq⟩ := subringIffMul_2.1 q.2
  by_cases hc : (⟨_, hq⟩ : B) ∈ P
  · right
    rw [isUnitIffSubring]
    have hscImpl : (s - ⟨_, hq⟩ : B) ∉ P := fun h => hs (by simpa using P.add_mem h hc)
    have e : ((1 - q : subringInProof_439 B P hP) : κ) * s = ((s - ⟨_, hq⟩ : B) : κ) := by
      push_cast; ring
    have h0 : ((1 - q : subringInProof_439 B P hP) : κ) ≠ 0 := by
      intro h; rw [h, zero_mul] at e; exact valueNeZero_597 hscImpl e.symm
    refine ⟨h0, s - ⟨_, hq⟩, hscImpl, ?_⟩
    rw [← e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
  · left
    rw [isUnitIffSubring]
    have h0 : (q : κ) ≠ 0 := by
      intro h; apply hc; have : (⟨_, hq⟩ : B) = 0 := Subtype.ext (by simp [h])
      rw [this]; exact P.zero_mem
    refine ⟨h0, ⟨_, hq⟩, hc, ?_⟩
    show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2

theorem isNoetherianRingSubring_2 [IsNoetherianRing B] : IsNoetherianRing (subringInProof_439 B P hP) := by
  refine ⟨fun J => ?_⟩
  let i : B →+* subringInProof_439 B P hP := Subring.inclusion bLeSubring_3
  have hJImpl : J = Ideal.map i (Ideal.comap i J) := by
    refine le_antisymm (fun q hq => ?_) Ideal.map_comap_le
    obtain ⟨s, hs, hqs⟩ := subringIffMul_2.1 q.2
    have hc : (⟨_, hqs⟩ : B) ∈ Ideal.comap i J := by
      rw [Ideal.mem_comap]
      have : i ⟨_, hqs⟩ = q * i s := Subtype.ext rfl
      rw [this]; exact Ideal.mul_mem_right _ J hq
    have : q = i ⟨_, hqs⟩ * ⟨_, subringMembership_79 hs⟩ := Subtype.ext (by
      show (q : κ) = (q : κ) * s * (s : κ)⁻¹
      rw [mul_assoc, mul_inv_cancel₀ (valueNeZero_597 hs), mul_one])
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem i hc)
  rw [hJImpl]; exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap i J)) i
end

theorem submoduleIffMul_9 {B : Type} [CommRing B] (Y W r : B) :
    r ∈ (⊥ : Submodule B (B ⧸ Ideal.span {Y})).colon {Submodule.Quotient.mk W} ↔ ∃ c : B, c * Y = r * W := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mem_span_singleton']

theorem bMembership_13 (B : Subring κ) [IsNoetherianRing B] (hic : ∀ q : κ, IsIntegral B q → q ∈ B)
    (hfr : ∀ q : κ, ∃ a ∈ B, ∃ c ∈ B, q = a / c) (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ q ∈ B, q ∈ O) → (∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B) → b ∈ O) :
    b ∈ B := by
  by_contra hStepEqLeISup
  obtain ⟨x, hx, y, hy, rfl⟩ := hfr b
  have hy0 : y ≠ 0 := by rintro rfl; apply hStepEqLeISup; rw [div_zero]; exact B.zero_mem
  set X : B := ⟨x, hx⟩
  set Y : B := ⟨y, hy⟩
  have hX : (Submodule.Quotient.mk X : B ⧸ Ideal.span {Y}) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    apply hStepEqLeISup
    have e : x / y = c := by
      rw [div_eq_iff hy0]; exact (congrArg Subtype.val hc).symm.trans (by push_cast; rfl)
    rw [e]; exact c.2
  obtain ⟨P, hPa, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ hX
  obtain ⟨hPp, zzImpl, hPz⟩ := isAssociatedPrime_iff.1 hPa
  obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ zzImpl
  have hP : ∀ r : B, r ∈ P ↔ ∃ c : B, (c : κ) * y = r * Z := by
    intro r; rw [hPz, submoduleIffMul_9]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have polynomialInProof_119 : ∀ s : B, (∃ c : B, (c : κ) * y = s * x) → s ∈ P := by
    rintro s ⟨c, hc⟩; apply hle; rw [submoduleIffMul_9]; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have h1P : (1 : B) ∉ P := (Ideal.ne_top_iff_one P).1 hPp.ne_top
  have hZ0 : (Z : κ) ≠ 0 := by
    intro h; apply h1P; rw [hP]; exact ⟨0, by simp [h]⟩
  have hYBound : Y ∈ P := (hP Y).2 ⟨Z, by ring⟩
  by_cases hcaseImpl : ∃ p ∈ P, ∃ c : B, (c : κ) * y = p * Z ∧ c ∉ P
  · obtain ⟨p, hp, c, hcp, hc⟩ := hcaseImpl
    haveI : IsLocalRing (subringInProof_439 B P hPp) := isLocalRingSubring_3
    haveI : IsNoetherianRing (subringInProof_439 B P hPp) := isNoetherianRingSubring_2
    have hπ : y / Z ∈ subringInProof_439 B P hPp := ⟨c, hc, by
      have e : y / Z * c = p := by field_simp; linear_combination hcp
      rw [e]; exact p.2⟩
    have hβ : Z / y ∉ subringInProof_439 B P hPp := by
      rintro ⟨s, hs, hm⟩
      apply hs; rw [hP]; refine ⟨⟨_, hm⟩, ?_⟩
      show Z / y * s * y = s * Z
      field_simp
    let π : subringInProof_439 B P hPp := ⟨y / Z, hπ⟩
    have hVMembership_2 : ¬ IsUnit π := by
      rw [isUnitIffSubring]; rintro ⟨-, h⟩; apply hβ
      have e : ((π : subringInProof_439 B P hPp) : κ)⁻¹ = Z / y := by show (y / Z)⁻¹ = Z / y; rw [inv_div]
      rw [← e]; exact h
    have hValueNeZero : π ≠ 0 := by
      intro h; have := congrArg Subtype.val h
      change y / Z = 0 at this
      exact div_ne_zero hy0 hZ0 this
    have hnfImpl : ¬ IsField (subringInProof_439 B P hPp) := by
      intro hf; obtain ⟨w, hw⟩ := hf.mul_inv_cancel hValueNeZero; exact hVMembership_2 (isUnitInProof_93 _ _ hw)
    have hIsLocalRingEqBy_2 : Submodule.IsPrincipal (IsLocalRing.maximalIdeal (subringInProof_439 B P hPp)) := by
      refine ⟨⟨π, le_antisymm (fun q hq => ?_) ?_⟩⟩
      · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hq
        obtain ⟨s, hs, hqs⟩ := subringIffMul_2.1 q.2
        have hC : (⟨_, hqs⟩ : B) ∈ P := by
          by_contra hC
          apply hq; rw [isUnitIffSubring]
          have h0 : (q : κ) ≠ 0 := by
            intro h; apply hC; have : (⟨_, hqs⟩ : B) = 0 := Subtype.ext (by simp [h])
            rw [this]; exact P.zero_mem
          refine ⟨h0, ⟨_, hqs⟩, hC, ?_⟩
          show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
          rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
        obtain ⟨c₂, hc₂⟩ := (hP _).1 hC
        have hMvPowerSeriesIdentity_2 : (q : κ) * (Z / y) ∈ subringInProof_439 B P hPp := ⟨s, hs, by
          have e : (q : κ) * (Z / y) * s = c₂ := by
            field_simp; linear_combination (-1 : κ) * hc₂
          rw [e]; exact c₂.2⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨_, hMvPowerSeriesIdentity_2⟩, Subtype.ext ?_⟩
        show (q : κ) * (Z / y) * (y / Z) = q
        field_simp
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (IsLocalRing.mem_maximalIdeal _).2 hVMembership_2
    have key := (IsDiscreteValuationRing.TFAE (subringInProof_439 B P hPp) hnfImpl).out 5 2 (by rfl) (by rfl)
    have hVrEqExp : ValuationRing (subringInProof_439 B P hPp) := key.1 hIsLocalRingEqBy_2
    have hvalImpl : ∀ q : κ, q ∈ subringInProof_439 B P hPp ∨ q⁻¹ ∈ subringInProof_439 B P hPp := by
      intro q
      obtain ⟨a, ha, d, hd, rfl⟩ := hfr q
      by_cases ha0 : a = 0
      · left; rw [ha0, zero_div]; exact Subring.zero_mem _
      by_cases hd0Impl : d = 0
      · left; rw [hd0Impl, div_zero]; exact Subring.zero_mem _
      obtain ⟨w, hw | hw⟩ := PreValuationRing.cond (⟨a, bLeSubring_3 ha⟩ : subringInProof_439 B P hPp) ⟨d, bLeSubring_3 hd⟩
      · right
        have e : (a / d)⁻¹ = w := by
          have := congrArg Subtype.val hw
          change a * (w : κ) = d at this
          rw [inv_div, div_eq_iff ha0, ← this]; ring
        rw [e]; exact w.2
      · left
        have e : a / d = w := by
          have := congrArg Subtype.val hw
          change d * (w : κ) = a at this
          rw [div_eq_iff hd0Impl, ← this]; ring
        rw [e]; exact w.2
    let O : ValuationSubring κ := { subringInProof_439 B P hPp with mem_or_inv_mem' := hvalImpl }
    have hO1 : ∀ q ∈ B, q ∈ O := fun q hq => show q ∈ subringInProof_439 B P hPp from bLeSubring_3 hq
    have hO2 : ∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B := by
      intro q hq
      obtain ⟨t, ht, hqt⟩ := (subringIffMul_2 (B := B) (P := P) (hP := hPp)).1 hq
      have hOMembership_3 : (t : κ) ∈ O := show (t : κ) ∈ subringInProof_439 B P hPp from bLeSubring_3 t.2
      have hSubringIdentity_65 : (t : κ)⁻¹ ∈ O := show (t : κ)⁻¹ ∈ subringInProof_439 B P hPp from subringMembership_79 ht
      have hu : IsUnit (⟨t, hOMembership_3⟩ : O) :=
        isUnitInProof_93 _ ⟨(t : κ)⁻¹, hSubringIdentity_65⟩ (Subtype.ext (by
          show (t : κ) * (t : κ)⁻¹ = 1
          exact mul_inv_cancel₀ (valueNeZero_597 ht)))
      have hvImpl : O.valuation (t : κ) = 1 := (O.valuation_eq_one_iff ⟨t, hOMembership_3⟩).1 hu
      exact ⟨t, t.2, hvImpl, hqt⟩
    have hbO := hb O hO1 hO2
    obtain ⟨s, hs, hm⟩ := (subringIffMul_2 (B := B) (P := P) (hP := hPp)).1 hbO
    exact hs (polynomialInProof_119 s ⟨⟨_, hm⟩, by show x / y * s * y = s * x; field_simp⟩)
  · simp only [not_exists, not_and, not_not] at hcaseImpl
    let N : Submodule B κ := Submodule.map (Algebra.linearMap B κ) P
    have inlInr : N ≠ ⊥ := by
      intro h
      have : (y : κ) ∈ N := Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) hYBound
      rw [h, Submodule.mem_bot] at this; exact hy0 this
    have hSubmoduleIdentity_24 : N.FG := Submodule.FG.map (Algebra.linearMap B κ) (IsNoetherian.noetherian P)
    have hint : IsIntegral B (Z / y : κ) := by
      refine isIntegral_of_smul_mem_submodule N inlInr hSubmoduleIdentity_24 _ fun n hn => ?_
      obtain ⟨p, hp, rfl⟩ := (Submodule.mem_map (f := Algebra.linearMap B κ)).1 hn
      obtain ⟨c, hc⟩ := (hP p).1 hp
      have hcP := hcaseImpl p hp c hc
      have e : (Z / y : κ) • (Algebra.linearMap B κ p) = Algebra.linearMap B κ c := by
        show Z / y * p = c
        field_simp; linear_combination (-1 : κ) * hc
      rw [e]; exact Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) hcP
    have hmem := hic _ hint
    apply h1P; rw [hP]; refine ⟨⟨_, hmem⟩, ?_⟩
    show Z / y * y = 1 * Z
    field_simp

def subringInProof_371 {A : Type} [CommRing A] (r : A →+* κ) (h : A) : Subring κ where
  carrier := {q | ∃ N : ℕ, ∃ a, r h ^ N * q = r a}
  mul_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, a * b, by rw [map_mul, ← ha, ← hb]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, h ^ M * a + h ^ N * b, by rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro q ⟨N, a, ha⟩
    exact ⟨N, -a, by rw [map_neg, ← ha]; ring⟩

theorem powIdentity_969 {A : Type} [CommRing A] (r : A →+* κ) (h : A)
    (hn : r h ≠ 0 → IsNoetherianRing (subringInProof_371 r h))
    (hic : r h ≠ 0 → ∀ q : κ, IsIntegral (subringInProof_371 r h) q → q ∈ subringInProof_371 r h)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 →
      (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) → b ∈ O) :
    ∃ (N : ℕ) (a : A), r h ^ (N + 1) * b = r a := by
  by_cases hu : r h = 0
  · exact ⟨0, 0, by simp [hu]⟩
  haveI := hn hu
  have hSubringIdentity_45 : ∀ a, r a ∈ subringInProof_371 r h := fun a => ⟨0, a, by simp⟩
  have hinv : (r h)⁻¹ ∈ subringInProof_371 r h := ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩
  have hFrMembership : ∀ q : κ, ∃ a ∈ subringInProof_371 r h, ∃ c ∈ subringInProof_371 r h, q = a / c := by
    intro q; obtain ⟨a, a', rfl⟩ := hfr q; exact ⟨_, hSubringIdentity_45 a, _, hSubringIdentity_45 a', rfl⟩
  obtain ⟨N, a, ha⟩ := bMembership_13 (subringInProof_371 r h) (hic hu) hFrMembership b (fun O h1 h2 => by
    have hu1 : r h ∈ O := h1 _ (hSubringIdentity_45 h)
    have hu2 : (r h)⁻¹ ∈ O := h1 _ hinv
    have hv1 : O.valuation (r h) = 1 := (O.valuation_eq_one_iff ⟨r h, hu1⟩).1
      (isUnitInProof_93 _ ⟨(r h)⁻¹, hu2⟩ (Subtype.ext (by
        show r h * (r h)⁻¹ = 1
        exact mul_inv_cancel₀ hu)))
    refine hb O (fun a => h1 _ (hSubringIdentity_45 a)) hv1 fun y hy => ?_
    obtain ⟨t, ⟨N, a', ha'⟩, hvImpl, ⟨M, a'', ha''⟩⟩ := h2 y hy
    refine ⟨h ^ N * a'', a' * h ^ M, ?_, ?_⟩
    · rw [map_mul, map_pow, ← ha']
      simp [Valuation.map_mul, Valuation.map_pow, hvImpl, hv1]
    · rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← ha'']; ring)
  exact ⟨N, h * a, by rw [map_mul, ← ha]; ring⟩

theorem isNoetherianRingSubring {R : Type} [CommRing R] (C : Subring R) {ι : Type} [Finite ι] (z : ι → R)
    (r : Subring.closure ((C : Set R) ∪ Set.range z) →+* κ) (h : Subring.closure ((C : Set R) ∪ Set.range z))
    (hu : r h ≠ 0)
    (hfieldImpl : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), a.1 ∈ C → r a ≠ 0 →
      ∃ a' : Subring.closure ((C : Set R) ∪ Set.range z), a'.1 ∈ C ∧ r a * r a' = 1) :
    IsNoetherianRing (subringInProof_371 r h) := by
  let S0 : Subring κ := (C.comap (Subring.closure ((C : Set R) ∪ Set.range z)).subtype).map r
  have hS0 : ∀ x ∈ S0, x⁻¹ ∈ S0 := by
    rintro x ⟨a, ha, rfl⟩
    by_cases h0 : r a = 0
    · rw [h0, inv_zero]; exact S0.zero_mem
    obtain ⟨a', ha', he⟩ := hfieldImpl a ha h0
    exact ⟨a', ha', eq_inv_of_mul_eq_one_right he⟩
  let mvPolynomialInProof : Subfield κ := { toSubring := S0, inv_mem' := hS0 }
  let s : Set κ := insert (r h)⁻¹ (Set.range fun i => r ⟨z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩)
  have hs : s.Finite := (Set.finite_range _).insert _
  let subalgebraMvPolynomial_10 : Subalgebra mvPolynomialInProof κ := { subringInProof_371 r h with
    algebraMap_mem' := fun x => by
      obtain ⟨a, -, ha⟩ := x.2
      exact ⟨0, a, by rw [pow_zero, one_mul]; exact ha.symm⟩ }
  have key : (Algebra.adjoin mvPolynomialInProof s).toSubring = subringInProof_371 r h := by
    refine le_antisymm (fun q hq => ?_) (fun q hq => ?_)
    · have hsub : s ⊆ subalgebraMvPolynomial_10 := by
        rw [Set.insert_subset_iff]
        refine ⟨⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact ⟨0, _, by rw [pow_zero, one_mul]⟩
      exact Algebra.adjoin_le hsub hq
    · obtain ⟨N, a, ha⟩ := hq
      have hT : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), r a ∈ Algebra.adjoin mvPolynomialInProof s := by
        let T : Subring (Subring.closure ((C : Set R) ∪ Set.range z)) := (Algebra.adjoin mvPolynomialInProof s).toSubring.comap r
        have hG : ((C : Set R) ∪ Set.range z) ⊆ T.map (Subring.closure ((C : Set R) ∪ Set.range z)).subtype := by
          intro x hx
          refine ⟨⟨x, Subring.subset_closure hx⟩, ?_, rfl⟩
          rcases hx with hx | ⟨i, rfl⟩
          · exact Subalgebra.algebraMap_mem (Algebra.adjoin mvPolynomialInProof s)
              (⟨r ⟨x, Subring.subset_closure (Or.inl hx)⟩, ⟨x, Subring.subset_closure (Or.inl hx)⟩, hx, rfl⟩ : mvPolynomialInProof)
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
        intro a
        obtain ⟨a', ha', he⟩ := (Subring.closure_le.2 hG) a.2
        have : a' = a := Subtype.ext he
        rw [← this]; exact ha'
      have e : q = ((r h)⁻¹) ^ N * r a := by
        rw [← ha, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _) (hT a)
  have hfg : (Algebra.adjoin mvPolynomialInProof s).FG := by
    have := Subalgebra.fg_adjoin_finset (R := mvPolynomialInProof) hs.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  haveI : Algebra.FiniteType mvPolynomialInProof (Algebra.adjoin mvPolynomialInProof s) := (Subalgebra.fg_iff_finiteType _).1 hfg
  haveI : IsNoetherianRing (Algebra.adjoin mvPolynomialInProof s) := Algebra.FiniteType.isNoetherianRing mvPolynomialInProof _
  haveI : IsNoetherianRing (Algebra.adjoin mvPolynomialInProof s).toSubring := ‹IsNoetherianRing (Algebra.adjoin mvPolynomialInProof s)›
  exact isNoetherianRing_of_ringEquiv (Algebra.adjoin mvPolynomialInProof s).toSubring (RingEquiv.subringCongr key)

open scoped TensorProduct in
theorem isIntegrallyClosedInProof_14 (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    [Algebra R S] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let M : Submonoid S := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  haveI hloc : IsLocalization M (S ⊗[R] K) := inferInstance
  have hM : M ≤ nonZeroDivisors S := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have hreg : IsSMulRegular S a :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero ha))
    apply one_ne_zero (α := S)
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [Algebra.smul_def, h0, zero_mul, smul_zero]
  haveI : IsDomain (S ⊗[R] K) := IsLocalization.isDomain_of_le_nonZeroDivisors (S ⊗[R] K) hM
  let e := (Algebra.TensorProduct.comm R S K).toRingEquiv
  haveI : IsDomain (K ⊗[R] S) := e.symm.injective.isDomain _
  haveI : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  have hT' : IsField (K ⊗[R] S) := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have hT : IsField (S ⊗[R] K) := MulEquiv.isField hT' e.toMulEquiv
  letI : Field (S ⊗[R] K) := hT.toField
  haveI : FaithfulSMul S (S ⊗[R] K) :=
    (faithfulSMul_iff_algebraMap_injective S (S ⊗[R] K)).2 (IsLocalization.injective (S ⊗[R] K) hM)
  haveI : IsFractionRing S (S ⊗[R] K) := IsFractionRing.of_field S (S ⊗[R] K) fun z => by
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj M z
    refine ⟨x, s, ?_⟩
    have hs0 : algebraMap S (S ⊗[R] K) s ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ hM (hM s.2)
    rw [eq_div_iff hs0]; exact hs
  have key : ∀ w : S ⊗[R] integralClosure R K, ∃ y : S,
      ((TensorProduct.toIntegralClosure R S K w : integralClosure S (S ⊗[R] K)) : S ⊗[R] K) =
        algebraMap S (S ⊗[R] K) y := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s c =>
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).1 c.2
      refine ⟨a • s, ?_⟩
      show s ⊗ₜ[R] (c : K) = (a • s) ⊗ₜ[R] (1 : K)
      rw [← ha, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
      exact ⟨y₁ + y₂, by rw [map_add, Subalgebra.coe_add, hy₁, hy₂, map_add]⟩
  refine (isIntegrallyClosed_iff (S ⊗[R] K)).2 fun {x} hx => ?_
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  obtain ⟨y, hy⟩ := key w
  exact ⟨y, by rw [← hy, hw]⟩

open scoped TensorProduct in
theorem qMemSubring {O A : Type} [CommRing O] [CommRing A] {ι : Type} [Finite ι] (incl : O →+* A) (y : ι → A)
    (r : A →+* κ) (h : A) (hu : r h ≠ 0)
    (het : ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)).Etale)
    (hkerImpl : ∀ a, r a = 0 → a ∈ Ideal.map incl (RingHom.ker (r.comp incl)))
    (hfieldImpl : ∀ o, r (incl o) ≠ 0 → ∃ o', r (incl o) * r (incl o') = 1)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') :
    ∀ q : κ, IsIntegral (subringInProof_371 r h) q → q ∈ subringInProof_371 r h := by
  classical
  let f : MvPolynomial ι O →+* Localization.Away h :=
    (algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)
  letI : Algebra (MvPolynomial ι O) (Localization.Away h) := f.toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O) (Localization.Away h) := het
  let 𝔪 : Ideal O := RingHom.ker (r.comp incl)
  have minpolyInProof_5 : IsField (O ⧸ 𝔪) := by
    refine ⟨⟨0, 1, fun h01Impl => ?_⟩, mul_comm, fun {a} ha => ?_⟩
    · have : (1 : O) ∈ 𝔪 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h01Impl.symm
      rw [RingHom.mem_ker, map_one] at this; exact one_ne_zero this
    · obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
      have ho : r (incl o) ≠ 0 := by
        intro h0; apply ha; rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]; exact h0
      obtain ⟨o', ho'⟩ := hfieldImpl o ho
      refine ⟨Ideal.Quotient.mk 𝔪 o', ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq, RingHom.mem_ker]
      simp [ho']
  haveI hmax : 𝔪.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔪 minpolyInProof_5
  letI : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let I₀ : Ideal (MvPolynomial ι O) := Ideal.map MvPolynomial.C 𝔪
  let e₁ := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := ι) 𝔪
  haveI : IsDomain (MvPolynomial ι O ⧸ I₀) := e₁.symm.toRingEquiv.injective.isDomain (e₁.symm.toRingEquiv.toRingHom)
  haveI : UniqueFactorizationMonoid (MvPolynomial ι O ⧸ I₀) :=
    e₁.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let ψ : Localization.Away h →+* κ := IsLocalization.Away.lift h (isUnit_iff_ne_zero.2 hu)
  have hψ : ∀ (a : A) (N : ℕ), ψ (IsLocalization.mk' (Localization.Away h) a
      (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) * r h ^ N = r a := by
    intro a N
    rw [← map_pow, ← IsLocalization.Away.lift_eq (S := Localization.Away h) h (isUnit_iff_ne_zero.2 hu) (h ^ N), ← map_mul,
      IsLocalization.mk'_spec, IsLocalization.Away.lift_eq (S := Localization.Away h)]
  have hfC : ∀ o, f (MvPolynomial.C o) = algebraMap A (Localization.Away h) (incl o) := by
    intro o; simp [f]
  have hRingHomEqIdeal_2 : RingHom.ker ψ = Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
    refine le_antisymm (fun s hs => ?_) ?_
    · obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      have hra : r a = 0 := by
        rw [← hψ a N, RingHom.mem_ker.1 hs, zero_mul]
      have ha := hkerImpl a hra
      have hmapImpl : Ideal.map (algebraMap A (Localization.Away h)) (Ideal.map incl 𝔪) ≤
          Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
        rw [Ideal.map_map, Ideal.map_map]
        apply le_of_eq; congr 1
        exact RingHom.ext fun o => (hfC o).symm
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (hmapImpl (Ideal.mem_map_of_mem _ ha))
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro o ho
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker]
      show ψ (f (MvPolynomial.C o)) = 0
      rw [hfC, IsLocalization.Away.lift_eq (S := Localization.Away h)]
      exact ho
  have hrange : ψ.range = subringInProof_371 r h := by
    refine le_antisymm ?_ (fun q hq => ?_)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      exact ⟨N, a, by rw [mul_comm]; exact hψ a N⟩
    · obtain ⟨N, a, ha⟩ := hq
      refine ⟨IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h), ?_⟩
      have h1 := hψ a N
      rw [← ha, mul_comm (r h ^ N)] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ hu) h1
  let e : (MvPolynomial ι O ⧸ I₀) ⊗[MvPolynomial ι O] Localization.Away h ≃+* subringInProof_371 r h :=
    (Algebra.TensorProduct.comm (MvPolynomial ι O) _ _).toRingEquiv.trans
      (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.Away h) I₀).symm.toRingEquiv.trans
        (Ideal.quotEquivOfEq hRingHomEqIdeal_2.symm)).trans
        ((RingHom.quotientKerEquivRange ψ).trans (RingEquiv.subringCongr hrange)))
  letI : Algebra (MvPolynomial ι O ⧸ I₀) (subringInProof_371 r h) :=
    (e.toRingHom.comp (algebraMap (MvPolynomial ι O ⧸ I₀) _)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O ⧸ I₀) (subringInProof_371 r h) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun x => rfl)
  haveI : IsIntegrallyClosed (subringInProof_371 r h) := isIntegrallyClosedInProof_14 (MvPolynomial ι O ⧸ I₀) (subringInProof_371 r h)
  haveI : FaithfulSMul (subringInProof_371 r h) κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  haveI : IsFractionRing (subringInProof_371 r h) κ := IsFractionRing.of_field _ κ fun z => by
    obtain ⟨a, a', rfl⟩ := hfr z
    exact ⟨⟨r a, 0, a, by simp⟩, ⟨r a', 0, a', by simp⟩, rfl⟩
  intro q hq
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := subringInProof_371 r h) (K := κ)).1 hq
  rw [← hw]; exact w.2

theorem topEqOne_5 {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
    (hr : ∀ a, r a = 0 ↔ a ∈ m.aevalIdentity_2 V ⊤) (a : m.A V ⊤) (ha : a.1 ∈ T.coeffEqSupport V ⊤) (hra : r a ≠ 0) :
    ∃ a' : m.A V ⊤, a'.1 ∈ T.coeffEqSupport V ⊤ ∧ r a * r a' = 1 := by
  obtain ⟨b, hb, hab⟩ := ha
  have hbV : ((b : AlgebraicNumbersImpl) : ℂ) ∈ V := hb.1
  have hvImpl : V.valuation ((b : AlgebraicNumbersImpl) : ℂ) = 1 := by
    by_contra hNeInProof
    have hlt : V.valuation ((b : AlgebraicNumbersImpl) : ℂ) < 1 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 hbV) hNeInProof
    apply hra; rw [hr]
    exact Ideal.subset_span ⟨b, hlt, hab.symm⟩
  have hb0Impl : b ≠ 0 := by
    rintro rfl; simp at hvImpl
  have hiV : ((b⁻¹ : AlgebraicNumbersImpl) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have e : ((b⁻¹ : AlgebraicNumbersImpl) : ℂ) = ((b : AlgebraicNumbersImpl) : ℂ)⁻¹ := by simp
    rw [e, map_inv₀, hvImpl, inv_one]
  have hmem : algebraMap AlgebraicNumbersImpl T.R b⁻¹ ∈ T.coeffEqSupport V ⊤ := ⟨b⁻¹, ⟨hiV, by simp⟩, rfl⟩
  refine ⟨⟨_, Subring.subset_closure (Or.inl hmem)⟩, hmem, ?_⟩
  rw [← map_mul]
  have e : a * ⟨_, Subring.subset_closure (Or.inl hmem)⟩ = 1 := Subtype.ext (by
    show a.1 * algebraMap AlgebraicNumbersImpl T.R b⁻¹ = 1
    rw [← hab, ← map_mul, mul_inv_cancel₀ hb0Impl, map_one])
  rw [e, map_one]

def ProConditionIsIntegralCondition : Prop := ProCondition fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = prodMemF m c I → r h ≠ 0 →
  ∀ q : κ, IsIntegral (subringInProof_371 r h) q → q ∈ subringInProof_371 r h

theorem CompleteSpaceCondition (H : ProConditionIsIntegralCondition) : PtsTailGtCondition := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h hh b hb
  exact powIdentity_969 r h (fun hu => isNoetherianRingSubring (T.coeffEqSupport V ⊤) m.z r h hu (topEqOne_5 hR.1))
    (H T m m' V p κ κ' r r' hG hG' hR hR' c hc I h hh) hR.2 b hb

theorem hGHR : ProConditionIsIntegralCondition := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h permInProof_12 hu
  obtain ⟨-, K, π, s, -, filterInProof_55⟩ := hG
  have l : T.coeffEqSupport V ⊤ ≤ m.A V ⊤ := fun x hx => Subring.subset_closure (Or.inl hx)
  have het := filterInProof_55.etaleLam ⊤ le_top c hc I h l (fun b => onePointSubfield m V (I b)) (by rw [permInProof_12]; rfl) (fun b => rfl)
  refine qMemSubring (Subring.inclusion l) (fun b => onePointSubfield m V (I b)) r h hu het ?_ ?_ hR.2
  · intro a ha
    have hspImpl : a ∈ m.aevalIdentity_2 V ⊤ := (hR.1 a).1 ha
    refine (Ideal.span_le.2 ?_) hspImpl
    rintro g ⟨b, hb, hgb⟩
    have hbV : ((b : AlgebraicNumbersImpl) : ℂ) ∈ V := (V.valuation_le_one_iff _).1 hb.le
    have hmem : algebraMap AlgebraicNumbersImpl T.R b ∈ T.coeffEqSupport V ⊤ := ⟨b, ⟨hbV, by simp⟩, rfl⟩
    have hg : g = Subring.inclusion l ⟨_, hmem⟩ := Subtype.ext hgb
    have hg0 : r g = 0 := (hR.1 g).2 (Ideal.subset_span ⟨b, hb, hgb⟩)
    show g ∈ Ideal.map (Subring.inclusion l) (RingHom.ker (r.comp (Subring.inclusion l)))
    rw [hg]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, ← hg]
    exact hg0
  · intro o ho
    obtain ⟨a', ha', he⟩ := topEqOne_5 hR.1 (Subring.inclusion l o) o.2 ho
    have e : Subring.inclusion l ⟨a'.1, ha'⟩ = a' := Subtype.ext rfl
    exact ⟨⟨a'.1, ha'⟩, by rw [e]; exact he⟩

theorem submoduleInProof_172 : PtsTailGtCondition := CompleteSpaceCondition hGHR

end PureShimura.IntegralExpansions
