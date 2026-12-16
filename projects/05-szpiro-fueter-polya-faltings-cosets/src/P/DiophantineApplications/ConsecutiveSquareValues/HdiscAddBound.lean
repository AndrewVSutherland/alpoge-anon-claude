module

public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
public import P.DiophantineApplications.ConsecutiveSquareValues.DiscrCondition
public import Mathlib.NumberTheory.MahlerMeasure

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial Arithmetic.V.EffectiveForm

private theorem evalNeZero_68 {f : ℤ[X]} (hf : f ≠ 0) (L : ℕ) :
    ∃ b ≤ f.natDegree, ∀ i < L, f.eval ((b * L + i : ℕ) : ℤ) ≠ 0 := by
  classical
  set Z := (Finset.range ((f.natDegree + 1) * L)).filter fun n : ℕ => f.eval (n : ℤ) = 0
  have hZImpl : Z.card ≤ f.natDegree := by
    refine (Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) (t := f.roots.toFinset)
      (fun n hn => ?_) fun m _ n _ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' f))
    · simp only [Z, Finset.mem_coe, Finset.mem_filter] at hn
      simp [hf, hn.2]
    · exact Nat.cast_injective h
  have hcard : (Z.image (· / L)).card < (Finset.range (f.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans hZImpl)
  obtain ⟨b, hb, hKMemSpan⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hb
  refine ⟨b, Nat.lt_succ_iff.mp hb, fun i hi h0 => hKMemSpan (Finset.mem_image.mpr
    ⟨b * L + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h0⟩, ?_⟩)⟩
  · calc b * L + i < (b + 1) * L := by rw [add_mul, one_mul]; omega
      _ ≤ (f.natDegree + 1) * L := Nat.mul_le_mul_right _ hb
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

private theorem taylorIsPrimitive {g : ℤ[X]} (hg : g.IsPrimitive) (a : ℤ) :
    (taylor a g).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hg ⊢
  intro d hd
  refine hg d ?_
  simpa [taylor_taylor] using map_dvd (taylorAlgHom (-a)) hd

private theorem normLeMahlerMeasure {q : ℂ[X]} (hlc : 1 ≤ ‖q.leadingCoeff‖) {w : ℂ}
    (hw : q.IsRoot w) : ‖w‖ ≤ q.mahlerMeasure := by
  have hq : q ≠ 0 := by
    rintro rfl
    norm_num at hlc
  calc ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
    _ ≤ (q.roots.map fun a => max 1 ‖a‖).prod :=
      Multiset.mem_le_prod_of_one_le (fun a => le_max_left 1 ‖a‖) ((mem_roots hq).mpr hw)
    _ ≤ q.mahlerMeasure := prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc

private theorem addBound_505 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    (r + 1) * (3 * G r + 1) ≤ G' r := by
  have h := hL.1
  have h₁ : r + 1 ≤ G^[1] r := h.valuationStrictBound_2 r
  have hB : G r ≤ G^[1] r := le_rfl
  have h₃ : 3 ≤ G^[2] r := le_trans (by norm_num) (h.powBoundInProof_7 r)
  have h₄ : 3 * G r ≤ G^[3] r := h.mulLeMax h₃ (h.up hB (by norm_num))
  have h₅ : 3 * G r + 1 ≤ G^[4] r :=
    h.add_memInProof h₄ (h.up (le_trans (by norm_num) (h.powBoundInProof_7 r)) (by norm_num))
  exact hL.le (h.mulLeMax (h.up h₁ (by norm_num)) h₅) (by norm_num)

theorem hdiscAddBound : LiftCondition_129 := by
  intro G G' hL hM r p c hp hd1Impl hdr hdisc hc hcrImpl hrunImpl
  set B := G r
  set L := 3 * B + 1
  have hlen := addBound_505 hL r
  obtain ⟨b, hb, hSumEqZero⟩ := evalNeZero_68 hp.ne_zero L
  have hbrImpl : b ≤ r := hb.trans hdr
  have key (j : ℕ) (hj : j ≤ 2 * B + 1) (z : ℂ) (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) :
      ‖z - ((b * L + j : ℕ) : ℂ)‖ ≤ B := by
    set q := taylor ((b * L + j : ℕ) : ℤ) p
    have hNatDegreeStrictBound : q.discr = p.discr := by
      simp only [q, taylor_apply]
      exact discrCondition p _
    have hq : (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B := by
      refine hM r q c (taylorIsPrimitive hp _) (by rwa [natDegree_taylor])
        (by rwa [hNatDegreeStrictBound]) hc hcrImpl fun i hi => ?_
      have heval : q.eval (i : ℤ) = p.eval ((b * L + (j + i) : ℕ) : ℤ) := by
        rw [taylor_eval]
        push_cast
        ring_nf
      have hlt : b * L + (j + i) < G' r :=
        calc b * L + (j + i) < (b + 1) * L := by rw [add_mul, one_mul]; omega
          _ ≤ (r + 1) * L := Nat.mul_le_mul_right _ (by omega)
          _ ≤ G' r := hlen
      have hNeInProof := hSumEqZero (j + i) (by omega)
      rw [leadingCoeff_taylor, hNatDegreeStrictBound, heval]
      exact ⟨hNeInProof, (hrunImpl _ hlt).resolve_left hNeInProof⟩
    refine le_trans (normLeMahlerMeasure ?_ ?_) hq
    · rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast,
        Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (taylorIsPrimitive hp _).ne_zero)
    · rw [IsRoot.def, map_taylor, taylor_eval, eq_intCast, Int.cast_natCast, sub_add_cancel]
      exact hz
  have hdegImpl : 0 < (p.map (Int.castRingHom ℂ)).degree := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_pos_iff_degree_pos.mp hd1Impl
  obtain ⟨z, hz⟩ := Complex.exists_root hdegImpl
  have h₀ := key 0 (by omega) z hz
  have h₁ := key (2 * B + 1) le_rfl z hz
  have hdist : ((2 * B + 1 : ℕ) : ℂ) = (z - ((b * L + 0 : ℕ) : ℂ)) -
      (z - ((b * L + (2 * B + 1) : ℕ) : ℂ)) := by
    push_cast
    ring
  have h₂ : ((2 * B + 1 : ℕ) : ℝ) ≤ B + B := by
    rw [← Complex.norm_natCast, hdist]
    exact (norm_sub_le _ _).trans (add_le_add h₀ h₁)
  push_cast at h₂
  linarith

end Corollaries.EffectiveNumberFieldBounds
