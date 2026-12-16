module

public import P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import P.Framework.GaussianModelRealization.FlatEvaluations.TagCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open PropDecidableFlatTheory

theorem tendstoBound_8 (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : CardMonoCondition (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), TagMatrixIccData r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (adjoinIdentity 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
          (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) elimDistinct
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (elimDistinct : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hsh : TendstoIdealMembershipCondition (elimDistinct : Filter ℕ) (logCard_13 n e) := fun c => (atTopLogCard n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := existsDataAtToNNReal F elimDistinct one_pos (logCard_13 n e) (logCard_13 n e) hsh hsh fun c k =>
      ⟨_, ((tendstoGtLogCard F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ finiteIndexInProof β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    tendstoGtTag F he hn hle hr⟩
  · exact powBoundInProof_441 F n e hr m hθ (fun k => tagInProof_6 θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact tagInProof_6 θ _)
  · exact powBoundInProof_441 F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact tagInProof_6 θ _)
      fun i => tagInProof_6 θ (a i)
  · exact tendsto_nhds_unique (TagMatrixCondition_3.ackMembership F hr ξ ζ) ((tendstoGtLogCard F he hn ξ ζ).mono_left hle)

end ArithmeticProofFramework.FlatRealization
