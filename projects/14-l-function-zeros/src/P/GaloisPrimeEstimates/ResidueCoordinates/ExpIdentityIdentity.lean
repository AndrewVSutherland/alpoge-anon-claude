module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.ReprSumSelfSubRightApplyTheory
open ArithmeticProofFramework ResidueGeometry ZeroFreeHalfPlane.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace SubRightApplyDvdOfMulDvdMulLeftTheory

theorem reprIdentity (b : Module.Basis D ℤ O) {q : ℕ} (y : expIdentity D q) (j : D) :
    b.repr (lieLeNorm b y) j = ((y j).val : ℤ) := by
  unfold lieLeNorm
  rw [b.repr_sum_self]

theorem reprIdentity_6 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) (j : D) :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem expIdentityIdentity (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    expIdentity_2 b q (t + t') = expIdentity_2 b q t + expIdentity_2 b q t' := by
  funext j; simp [expIdentity_2]

theorem subIdentity_91 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    expIdentity_2 b q (t - t') = expIdentity_2 b q t - expIdentity_2 b q t' := by
  funext j; simp [expIdentity_2]

theorem mulEqZero_61 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : expIdentity_2 b q ((q : O) * t) = 0 := by
  funext j; simp [expIdentity_2, reprIdentity_6]

theorem idealIff (b : Module.Basis D ℤ O) (q : ℕ) (t : O) :
    expIdentity_2 b q t = 0 ↔ ∃ e : O, t = (q : O) * e := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [expIdentity_2] using congrFun h j)
    refine ⟨∑ j, (b.repr t j / q) • b j, ?_⟩
    apply b.repr.injective
    ext j
    rw [reprIdentity_6, b.repr_sum_self, Int.mul_ediv_cancel' (hd j)]
  · rintro ⟨e, rfl⟩
    exact mulEqZero_61 b q e

theorem idealIff_7 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    expIdentity_2 b q t = expIdentity_2 b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← idealIff b q (t - t'), subIdentity_91, sub_eq_zero]

theorem mulIdentity_719 (b : Module.Basis D ℤ O) {q : ℕ} (π : O) {t t' : O}
    (h : expIdentity_2 b q t = expIdentity_2 b q t') : expIdentity_2 b q (π * t) = expIdentity_2 b q (π * t') := by
  obtain ⟨e, he⟩ := (idealIff_7 b q t t').1 h
  rw [idealIff_7]
  exact ⟨π * e, by rw [← mul_sub, he]; ring⟩

theorem zModIdentity_2 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : expIdentity D q) :
    expIdentity_2 b s (lieLeNorm b y) = fun j => ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (lieLeNorm b y) j : ℤ) : ZMod s) = _
  rw [reprIdentity, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem addIdentity_1210 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : expIdentity D q) (t : O) :
    expIdentity_2 b s (lieLeNorm b (expIdentity_3 b x t)) = expIdentity_2 b s (lieLeNorm b x + t) := by
  rw [zModIdentity_2 b h, expIdentityIdentity, zModIdentity_2 b h]
  funext j
  simp only [expIdentity_3, expIdentity_2, Pi.add_apply, map_add, map_intCast]

theorem subIdentity_201 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (r : expIdentity D q) (a : O) :
    expIdentity_2 b s (lieLeNorm b (r - expIdentity_2 b q a)) = expIdentity_2 b s (lieLeNorm b r - a) := by
  rw [zModIdentity_2 b h, subIdentity_91, zModIdentity_2 b h]
  funext j
  simp only [expIdentity_2, Pi.sub_apply, map_sub, map_intCast]

theorem univIdentity_89 (b : Module.Basis D ℤ O) {s M N : ℕ} [NeZero N] [NeZero M]
    (hNM : N = s * M) (u : O) (c : expIdentity D N) :
    (Finset.univ.filter fun z : expIdentity D M => expIdentity_2 b N (u + (s : O) * lieLeNorm b z) = c).card =
      if expIdentity_2 b s u = expIdentity_2 b s (lieLeNorm b c) then 1 else 0 := by
  have hs : (s : ℤ) ≠ 0 := by
    intro h0
    apply NeZero.ne N
    rw [hNM, show s = 0 by exact_mod_cast h0, zero_mul]
  have reflInProof_9 : (N : ℤ) = s * M := by rw [hNM]; push_cast; ring
  have key : ∀ z : expIdentity D M, expIdentity_2 b N (u + (s : O) * lieLeNorm b z) = c ↔
      ∀ j, (N : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := by
    intro z
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [expIdentity_2, reprIdentity_6, reprIdentity, map_add]
  have hReprIff : expIdentity_2 b s u = expIdentity_2 b s (lieLeNorm b c) ↔ ∀ j, (s : ℤ) ∣ ((c j).val : ℤ) - b.repr u j := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp only [expIdentity_2, reprIdentity]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
  have inj : ∀ z z' : expIdentity D M, expIdentity_2 b N (u + (s : O) * lieLeNorm b z) = c →
      expIdentity_2 b N (u + (s : O) * lieLeNorm b z') = c → z = z' := by
    intro z z' hz hz'
    rw [key] at hz hz'
    funext j
    have h1 := dvd_sub (hz' j) (hz j)
    have e : (s : ℤ) * (((z j).val : ℤ) - (z' j).val) =
        (((c j).val : ℤ) - (b.repr u j + s * (z' j).val)) -
          (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) := by ring
    have h2 : (s : ℤ) * M ∣ s * (((z j).val : ℤ) - (z' j).val) := by rw [← reflInProof_9, e]; exact h1
    have h3 := Int.dvd_of_mul_dvd_mul_left hs h2
    have h4 : (((z' j).val : ℤ) : ZMod M) = (((z j).val : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
    simpa using h4.symm
  split_ifs with hc
  · have hd := hReprIff.1 hc
    obtain ⟨k, hk⟩ : ∃ k : D → ℤ, ∀ j, (s : ℤ) * k j = ((c j).val : ℤ) - b.repr u j :=
      ⟨fun j => (((c j).val : ℤ) - b.repr u j) / s, fun j => Int.mul_ediv_cancel' (hd j)⟩
    have h0 : expIdentity_2 b N (u + (s : O) * lieLeNorm b (fun j => (k j : ZMod M))) = c := by
      rw [key]
      intro j
      have hm : (M : ℤ) ∣ k j - (((k j : ZMod M)).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp
      have e : ((c j).val : ℤ) - (b.repr u j + s * ((k j : ZMod M).val : ℤ)) =
          s * (k j - ((k j : ZMod M).val : ℤ)) := by rw [mul_sub, hk]; ring
      rw [reflInProof_9, e]
      exact mul_dvd_mul_left _ hm
    rw [Finset.card_eq_one]
    refine ⟨fun j => (k j : ZMod M), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => inj _ _ hz h0, fun hz => hz ▸ h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    rw [hReprIff]
    intro j
    have h1 := (key z).1 hz j
    have h2 : (s : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := dvd_trans ⟨M, reflInProof_9⟩ h1
    have e : ((c j).val : ℤ) - b.repr u j =
        (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) + s * (z j).val := by ring
    rw [e]
    exact dvd_add h2 (dvd_mul_right _ _)

open Classical in
theorem univIdentity_87 {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π : O}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hSStrictBound_2 : s ∣ ρ) (w : O) :
    (Finset.univ.filter fun r : expIdentity D ρ => expIdentity_2 b s (π * lieLeNorm b r) = expIdentity_2 b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : expIdentity D ρ => expIdentity_2 b s (π * lieLeNorm b r) = 0).card
      else 0 := by
  split_ifs with hw
  · have hmem : w ∈ Ideal.span {π, (s : O)} := by rw [hπ]; exact hw
    obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 hmem
    have hwa : expIdentity_2 b s w = expIdentity_2 b s (π * a) := by
      rw [← hae, expIdentityIdentity, mul_comm e, mulEqZero_61,     add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (expIdentity_2 b ρ a)) fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    rw [mulIdentity_719 b π (subIdentity_201 b hSStrictBound_2 r a),       mul_sub, subIdentity_91, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply hw
    obtain ⟨f, hf⟩ := (idealIff_7 b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨lieLeNorm b r, f, by linear_combination -hf⟩
    rw [hπ] at hmem
    exact (RingHom.mem_ker).1 hmem

end SubRightApplyDvdOfMulDvdMulLeftTheory

open SubRightApplyDvdOfMulDvdMulLeftTheory

open Classical in
theorem expIdentityIdentity_15 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hSDivisibility_2 : s ∣ N₁) (hSStrictBound_2 : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : expIdentity D N₁) (c : expIdentity D N),
      (Finset.univ.filter fun algebraMapEqSingle : expIdentity D ρ × expIdentity D M =>
        expIdentity_2 b N (lieLeNorm b (expIdentity_3 b x (π * lieLeNorm b algebraMapEqSingle.1)) + (s : O) * lieLeNorm b algebraMapEqSingle.2) = c).card =
        if ι (lieLeNorm b c) = ι (lieLeNorm b x) then K₀ else 0 := by
  refine ⟨(Finset.univ.filter fun r : expIdentity D ρ => expIdentity_2 b s (π * lieLeNorm b r) = 0).card, fun x c => ?_⟩
  have e1 : ∀ r : expIdentity D ρ,
      (∑ z : expIdentity D M, if expIdentity_2 b N (lieLeNorm b (expIdentity_3 b x (π * lieLeNorm b r)) + (s : O) * lieLeNorm b z) = c then 1 else 0) =
        if expIdentity_2 b s (π * lieLeNorm b r) = expIdentity_2 b s (lieLeNorm b c - lieLeNorm b x) then 1 else 0 := by
    intro r
    have hcondImpl : expIdentity_2 b s (lieLeNorm b (expIdentity_3 b x (π * lieLeNorm b r))) = expIdentity_2 b s (lieLeNorm b c) ↔
        expIdentity_2 b s (π * lieLeNorm b r) = expIdentity_2 b s (lieLeNorm b c - lieLeNorm b x) := by
      rw [addIdentity_1210 b hSDivisibility_2, expIdentityIdentity, subIdentity_91, eq_sub_iff_add_eq, add_comm]
    rw [← Finset.card_filter, univIdentity_89 b hNM]
    exact if_congr hcondImpl rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => e1 r,
    ← Finset.card_filter, univIdentity_87 b ι hπ hSStrictBound_2, map_sub, sub_eq_zero]

end ZeroFreeHalfPlane.Field.ReprSumSelfSubRightApplyTheory
