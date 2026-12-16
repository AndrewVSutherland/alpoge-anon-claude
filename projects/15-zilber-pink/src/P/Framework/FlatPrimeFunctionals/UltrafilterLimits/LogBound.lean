module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.EventuallyCurryIffTendstoNhds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem isAdmissibleInProof_3 [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop} {s : FilteredColumnSystem BinaryIndex ρ κ}
    {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

theorem ePosInProof_3 [DecidableEq ρ] [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem tendstoAtTop_2 : Tendsto (fun p : ℕ × ℕ => derivMemW p.2) filterInProof_2 (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [derivMemW, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (valuePos_37 j).mono fun p hp => hp.2)

theorem tendstoGtFilter : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) filterInProof_2 atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem aLeB_16 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilterInProof (𝓝 a))
    (hg : Tendsto g ultrafilterInProof (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in filterInProof_2, f p ≤ g p + K * derivMemW p.2 + K' / p.1) : a ≤ b := by
  have hle : (ultrafilterInProof : Filter (ℕ × ℕ)) ≤ filterInProof_2 := Ultrafilter.of_le filterInProof_2
  have h1 := (hg.add ((tendstoAtTop_2.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop tendstoGtFilter |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem aEqB_28 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilterInProof (𝓝 a))
    (hg : Tendsto g ultrafilterInProof (𝓝 b)) (h : ∀ᶠ p in filterInProof_2, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le filterInProof_2 h)

variable (Φ : FlatVleftIntegralUltrafilterData F I E)

theorem univIdentity_21 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (MoveCarrier E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.aevalIdentityIdentity_6, Flat.vleftIdentity, Φ.singleIdentity_14 p hp, vleftEqRange, vleftEqRange]
  congr 1
  ext
  simp

theorem addBound_218 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * derivMemW p.2 := by
  obtain ⟨K, hK⟩ := flatBound hE
  exact ⟨K, fun p hp => by rw [Φ.singleIdentity_14 p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem mulBoundInProof_80 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (algebraMapIdentity E) ≤ K * derivMemW p.2 := by
  obtain ⟨n, e, he⟩ := strictMonoEqUniv hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (algebraMapIdentity E) := ⟨⟨_, inlMembership_2⟩⟩
  rw [Φ.aevalIdentityIdentity_6, Flat.vleftIdentity]
  exact vleftLeMul hE p.2 (he.valueNonneg_3 _) he.aLeLast

private theorem expBound_146 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have hG0Impl : 0 < G := hL.trans_le hG
  have hb0Impl : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos hb0Impl, abs_of_pos hG0Impl, div_div, div_le_one (by positivity)]
    nlinarith
  have differentiableOnEqExp : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log hb0Impl, Real.exp_le_exp, Real.exp_log hb0Impl, div_le_iff₀ hG0Impl]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left hG0Impl.le hb)) (mul_pos hb0Impl hG0Impl).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul differentiableOnEqExp
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le hb0Impl.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem logBound_178 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hG0Impl : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (expBound_146 hL hG hK hb ht) (expBound_146 hL hG hK hb' ht'))
      _ = _ := by ring
  have h6Impl := mul_nonneg hG0Impl.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
