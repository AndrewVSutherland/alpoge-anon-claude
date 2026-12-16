import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsPowMulMemOfMemMap

noncomputable section

open Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory.FlatComapBoundMemSpanData

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} (G : FlatComapBoundMemSpanData Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.cardIdentity.M + 1) := G.latticeInProof_2

abbrev inlInr_21 (j : Fin (G.cardIdentity.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev indexInProof_4 (j : Fin (G.cardIdentity.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem inlInrIdentity_16 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.inlInr_21 (G.index p) = p.1 := by
  simp [inlInr_21]

@[simp]
theorem indexIdentity_17 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.indexInProof_4 (G.index p) = p.2 := by
  simp [indexInProof_4]

theorem indexEqZero_2 : G.index (0, 0) = 0 := G.latticeEqZero

theorem chartLeCardIdentity (j : Fin (G.cardIdentity.M + 1)) : Y.chartImpl (G.inlInr_21 j) ≤ G.cardIdentity.chartImpl j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [inlInrIdentity_16]
  exact G.boxIdentity_2 p.1 p.2

theorem indexMemCardIdentity (j : Fin (G.cardIdentity.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.indexInProof_4 j) ∈ G.cardIdentity.chartImpl j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [indexIdentity_17]
  exact G.ratFuncMembership p.1 p.2 m

theorem cardIdentityEqInlInr (j j' : Fin (G.cardIdentity.M + 1)) :
    G.cardIdentity.x j' / G.cardIdentity.x j =
      Y.x (G.inlInr_21 j') / Y.x (G.inlInr_21 j) * (G.g (G.indexInProof_4 j') / G.g (G.indexInProof_4 j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [inlInrIdentity_16, indexIdentity_17]
  exact G.cardIdentityEqMul p.1 p'.1 p.2 p'.2

theorem yMemAdjoin (j : Fin (G.cardIdentity.M + 1)) :
    ∀ y ∈ G.cardIdentity.chartImpl j,
      y ∈ Algebra.adjoin (Y.chartImpl (G.inlInr_21 j))
        (Set.range fun m => G.g m / G.g (G.indexInProof_4 j)) := by
  set S := Algebra.adjoin (Y.chartImpl (G.inlInr_21 j)) (Set.range fun m => G.g m / G.g (G.indexInProof_4 j))
  have hgen : ∀ j', G.cardIdentity.x j' / G.cardIdentity.x j ∈ S := by
    intro j'
    rw [cardIdentityEqInlInr]
    have h1 : G.g (G.indexInProof_4 j') / G.g (G.indexInProof_4 j) ∈ S := Algebra.subset_adjoin ⟨G.indexInProof_4 j', rfl⟩
    have hm : Y.x (G.inlInr_21 j') / Y.x (G.inlInr_21 j) ∈ Y.chartImpl (G.inlInr_21 j) :=
      Algebra.subset_adjoin ⟨G.inlInr_21 j', rfl⟩
    have h2 : Y.x (G.inlInr_21 j') / Y.x (G.inlInr_21 j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.chartImpl (G.inlInr_21 j))
    exact S.mul_mem h2 h1
  have hle : G.cardIdentity.chartImpl j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory.FlatComapBoundMemSpanData
