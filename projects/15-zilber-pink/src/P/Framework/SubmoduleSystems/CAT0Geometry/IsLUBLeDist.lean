module

public import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
import P.Framework.SubmoduleSystems.CAT0Geometry.AddBound2
import P.Framework.SubmoduleSystems.CAT0Geometry.InstCompleteSpaceSub
import P.Framework.SubmoduleSystems.CAT0Geometry.OfApply

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem tendstoGtAtTop_84 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => rankDistance (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => relNonneg _ _) (fun _ => relBound_13 _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := existsIsLUB hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact strictMonotoneLe hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (relNonneg _ _), RealValuedLattice.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (valueNonneg_8 _ _), subIdentity_3 (le n)]
  linarith [strictMonotoneLe (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : L2Point L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem grpOverEqENNReal : ∃ M : L2Point L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have hupImpl : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, expLeRange_2]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [shiftEqA] using G.monotoneGtShift (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [shiftEqA] using F.monotoneGtShift (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := existsIsLUB (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact strictMonotoneLe (hy hupImpl)⟩
  have finiteIndexInProof_16 : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.degreeOfLeN G).pt ≤ b := by simpa [term, expLeRange_2, ShiftLattice.shiftEqA] using finiteIndexInProof_16.1 h0
  have hhi : b ≤ (F.submoduleEqTop G).pt := by simpa using finiteIndexInProof_16.2 hupImpl
  obtain ⟨f₁, f₂⟩ := L2Point.integrableOnGtRel_3 hlo hhi
  refine ⟨⟨b, fun s hs => finiteIndexInProof_16.2 ?_, f₁, f₂⟩, finiteIndexInProof_16⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((ShiftLattice.shift s).monotone (finiteIndexInProof_16.1 ⟨t, rfl⟩))

private theorem distBound_252 {M : L2Point L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : L2Point L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ hMvPolynomialEqMul ha hb hsum using fun n : ℕ =>
    addLeENNReal (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (continuousGtDist F G H τ) (continuousInProof_15 F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => rankDistance (of_applyInProof F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendstoGtAtTop_84 (range_nonempty _) hM
      (fun n => ofApplyLeENNReal F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => relNonneg _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := addBound_134 (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (relBound_2 _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [relEqZero (termLeOfApply F G τ (a n) (δ n) hj), add_zero]
    exact (relLeRank_2 F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (hMvPolynomialEqMul n)) rankNonneg)
  have hc := ((tendstoGtLog_3 F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => distLeC hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((distBound_155 F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem isLUBLeDist : ∃ M : L2Point L,
    IsLUB (range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := grpOverEqENNReal F G hτ
  exact ⟨M, by simpa only [term, expLeRange_2] using hM, distBound_252 F G hτ hM⟩

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
