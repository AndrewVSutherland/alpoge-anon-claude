module

public import P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]
open RealValuedLattice

theorem stepStrictBound_4 (x : L2Filtration L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, rankDistance (x.step a) (x.step b) < ε := by
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := CompleteRankLattice.tendstoGtAtTop_6 (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, algebraMapInProof_157, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, algebraMapInProof_157, ?_⟩
  rw [subIdentity_3 (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem isClosedMembership {S : Set L} (hS : isAlgClosedIsLocalRing S ⊆ S) :
    IsClosed {x : L2Filtration L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := strictMonoGtStep hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [supCommInfCommEq]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := stepStrictBound_4 p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem isClosedBound : IsClosed {p : L2Filtration L × L2Filtration L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := strictMonoGtStep ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    strictMonoGtStep (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact xLeY_2 (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
