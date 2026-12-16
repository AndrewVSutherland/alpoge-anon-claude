import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem hgPre : FinrankConditionSpanCondition := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have fromBlocksIdentity := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((fromBlocksIdentity 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ tailGt X b.1 2 := fun β h => (fromBlocksIdentity 2).2.2.1 (affinePointSubset (fun _ h => aMembership_8 (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ gramEqDet (logHeightLeFinrank_2 b.1) (prodsImpl A (tailGt X b.1 30)) := sumIdentity_53 _ _ fun β h =>
    spanIdentityEq (r1 β) (affinePoint (.mulRight Ω (d β)) (fun a h' => aMembership_8 (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (fromBlocksIdentity 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine addIdentity_7 (aMembership_8 ((fromBlocksIdentity 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (spanIdentityEq (by simp) (affinePointSubset ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact aMembership_8 ((fromBlocksIdentity 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, j0Impl, j1Impl, j2Impl, -, hValuationSubringGtPowerSeries, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have k1Impl := Finset.sum_induction _ (ParTopCondition M β) j1Impl j0Impl fun γ (h : γ ∈ E) =>
    j2Impl _ (hValuationSubringGtPowerSeries (-ρ γ) (by simpa using r1 γ) _ (((fromBlocksIdentity 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert j1Impl _ _ (j1Impl _ _ (j2Impl _ (((fromBlocksIdentity 30).1 g).mp hg' β) _ (a2 β hβ))
    (j2Impl _ (((fromBlocksIdentity 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) k1Impl using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end Arithmetic.Parshin.Loc
