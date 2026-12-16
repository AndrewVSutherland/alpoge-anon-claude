import P.MilnorWoodMethod.GenericSimpleBranching.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem notNotInPrime (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) {g : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g} (hg : 0 < g) (hC : C.IsAdmissibleImpl)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.notInPrime := by
  rintro ⟨T, hT, hpowImpl⟩
  have hOrderDistinct := existsCastSubmatrix.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (existsCastSubmatrix.2 C.ring g hOrderDistinct).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, hpowImpl _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, hpowImpl _ le_rfl, pow_ne_zero _ hT.lamNeZero,
    pow_succ T (2 * g) ▸ hpowImpl _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).orderIdentity_6)
  have h := hOrderDistinct.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem singleIdentityHgood : ArithmeticCondition_172 := by
  intro cl existsCastSubmatrix pf mm subInProof_11 mapDomainEqDegree g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, hgood⟩ := subInProof_11 g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ relsInProof hU hmodImpl => ?_⟩
  have hvalImpl : ∀ x, (C.map (ρ x)).IsAdmissibleImpl := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.cardLeDistBound
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨hvalImpl x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have onePoint_33 : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → CoeffConditionCondition φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (shiftEqA _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).ValuationCondition := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.logBound_8 (hvalImpl x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.logBound_8 (hvalImpl x) (k := 2 * g + 6 + 1) (by omega) 0
    exact hgood (ρ x) φ f (y x) (relsInProof x) hφ (onePoint_33 x φ f hφ (hf.trans (shiftEqA _ _)))
  refine mapDomainEqDegree n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨hvalImpl _, hyg _, onePoint_33 _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, hIcoMembership⟩ := hmodImpl σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := hIcoMembership h₀
    obtain ⟨r, hr, -, hvImpl, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (notNotInPrime existsCastSubmatrix hg (hvImpl 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
