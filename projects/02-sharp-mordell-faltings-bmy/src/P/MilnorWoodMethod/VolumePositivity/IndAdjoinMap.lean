import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Filter

namespace Arithmetic.MilnorWood.VolumePositivity

private lemma fwdDiffIdentity_6 {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma fwdDiffIdentity_2 (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)}

private lemma bIdentity_30 (hl : EvalIdentityNeBotCondition) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank φ = b) : U.sSupEvalIdentity φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold SpaceMvPolynomialIsCoveringMapOnData.sSupEvalIdentity
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma fwdDiffEqGenus (hl : ModelCondition) (hc : GeneratorsCondition) (hU : U.MvPolynomialEvalCondition) {B : X → ℝ}
    (hB : U.LinearIndependentCondition B) : ∀ᶠ L in evalIdentity_9 n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.countableLeIntermediateField (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.asIdealEqP + (U.aevalNeIdeal L).transcendentalEqFinrank B + (U.aevalNeIdeal L).genusImpl := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.saturationInProof_2 n X U B hU hB] with L hL hG m hm
  obtain ⟨hspImpl, hdegImpl, -, -, transcendentalAlgebraMap_9, -⟩ := hL
  have h := congrFun (fwdDiffIdentity_6 (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.countableLeIntermediateField (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.saturationInProof X (U.aevalNeIdeal L) B m hspImpl (transcendentalAlgebraMap_9 B hB) hm, hdegImpl]

private lemma valueEqZero_925 (hl : ModelCondition) (hU : U.MvPolynomialEvalCondition) :
    ∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.aevalNeIdeal L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma evalIdentityEqB (hl : ModelCondition) (hc : GeneratorsCondition) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) : ∃ b : ℝ, ∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := fwdDiffEqGenus hl hc hU ((hl.detIdentityZeroLeOne (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.countableLeIntermediateField (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.countableLeIntermediateField ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [fwdDiffEqGenus hl hc hU hB, h0, valueEqZero_925 hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, valueEqZero_925 hl hU⟩
  | add φ ψ hφ hψ fwdDiffInProof_3 fwdDiffInProof_2 =>
    obtain ⟨b, hb⟩ := fwdDiffInProof_3
    obtain ⟨b', hb'⟩ := fwdDiffInProof_2
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨hspImpl, -, -, -, -, primeFactorsInProof_6, -⟩ := hL
    rw [(((hl.degree X (U.aevalNeIdeal L) hspImpl).2.2.2.2 φ (primeFactorsInProof_6 φ hφ)).2.2.1 ψ (primeFactorsInProof_6 ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨hspImpl, -, -, -, -, primeFactorsInProof_6, -⟩ := hL
    rw [((hl.degree X (U.aevalNeIdeal L) hspImpl).2.2.2.2 φ (primeFactorsInProof_6 φ hφ)).2.1 a, h1]

theorem indAdjoinMap : GeneratorsConditionCondition_4 := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.ContinuousOnClosedBallCondition φ → ∀ᶠ L in evalIdentity_9 n, (U.aevalNeIdeal L).transcendentalEqFinrank φ = U.sSupEvalIdentity φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := evalIdentityEqB hl hc hU hφ
    rwa [bIdentity_30 hl.line hb]
  have hLineIdentity := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply bIdentity_30 hl.line
    filter_upwards [key φ hφ, hLineIdentity] with L h1 hL
    obtain ⟨hspImpl, -, -, -, -, primeFactorsInProof_6, -⟩ := hL
    rw [((hl.degree X (U.aevalNeIdeal L) hspImpl).2.2.2.2 φ (primeFactorsInProof_6 φ hφ)).2.1 a, h1]
  · apply bIdentity_30 hl.line
    filter_upwards [key φ hφ, key ψ hψ, hLineIdentity] with L h1 h2 hL
    obtain ⟨hspImpl, -, -, -, -, primeFactorsInProof_6, -⟩ := hL
    rw [(((hl.degree X (U.aevalNeIdeal L) hspImpl).2.2.2.2 φ (primeFactorsInProof_6 φ hφ)).2.2.1 ψ (primeFactorsInProof_6 ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and hLineIdentity).exists
    obtain ⟨hspImpl, -, -, -, transcendentalAlgebraMap_9, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.aevalNeIdeal L) hspImpl).2.2.2.1 B (transcendentalAlgebraMap_9 B hB)
  · obtain ⟨L, h1⟩ := (fwdDiffEqGenus hl hc hU hB).exists
    exact ((hd n _).1 U.asIdealEqP ((U.aevalNeIdeal L).transcendentalEqFinrank B + (U.aevalNeIdeal L).genusImpl) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := fwdDiffEqGenus hl hc hU ((hl.detIdentityZeroLeOne (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((fwdDiffEqGenus hl hc hU hB).and
      (h0.and ((valueEqZero_925 hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.countableLeIntermediateField (B + (m : ℝ) • U.α)) : ℝ) - dim (U.countableLeIntermediateField ((m : ℝ) • U.α)))).1 0
      (U.sSupEvalIdentity B) fun m hm => by
        rw [fwdDiffIdentity_2, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end Arithmetic.MilnorWood.VolumePositivity
