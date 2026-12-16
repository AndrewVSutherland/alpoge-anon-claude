import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.RelativeDerivations.PermPowMemPow
import P.TranscendenceValuations.RelativeDerivations.SubringIdentity

set_option autoImplicit false
noncomputable section
namespace UniformPoints.PowLePowRightNonemptyOfCardLeTheory.V
open IntermediateField GT ValuationHeightToolkit Set UniformBounds UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
open Fintype (card)
theorem subgroupEquiv_2 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (vec : UniformBounds.MatrixDerivationCondition_2) (valuationInProof_5 : UniformBounds.ColIdentityCardCondition) : UniformBounds.FinrankConditionDimCondition fun k Ω R _ _ _ _ _ r ψ => GeneralType Ω R → ∀ s ≥ r + 4, CharZeroCondition_3 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ aevalDistinct_2 gt s hs L _ _ _ _ ι finrankEqSubmodule
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨tendstoGtAtTop, li, top⟩ := aevalDistinct_2
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι finrankEqSubmodule
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (valuationInProof_5 k Ω R fg ge r ψ ⟨tendstoGtAtTop, li, top⟩ (Fin s) L ι finrankEqSubmodule).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, existsSubalgebraIsAlgebraic, tb⟩ := rangeInclusion_2 _ top
  have finiteTypeEqSpec : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := existsSubalgebraIsAlgebraic h; ⟨(i, j), q.symm⟩
  have := finiteTypeEqSpec.fintype
  choose u u' hu using fun a : t => existsSubalgebraIsAlgebraic a.2
  obtain ⟨D, hD, -⟩ := (vEqZero Ω R fg t _ tb).1
  have euImpl : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := sMemEval ψ ⟨0, tendstoGtAtTop⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (euImpl ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => natDegreeNeEval δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, tendstoGtAtTop⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (disjointCen (AlgHom.id Ω L) δ).kroneckerMapEqTrace := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (finrankEqSubmodule.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, wbImpl⟩ := rangeInclusion_2 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (vEqZero E L ⟨S, hS'⟩ w _ wbImpl).1
  refine wbImpl.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
theorem monomialLeK (uniformPoints_23 : UniformPoints.W.RangeInsertCondition) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : UniformPoints.V.TotalDegreeCondition k s z) (l : s ≤ s') : UniformPoints.V.TotalDegreeCondition k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((uniformPoints_23 k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem uniformBounds_63 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (rel : UniformBounds.MvPolynomialCardCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (valuationBound_5 : UniformBounds.IntermediateFieldIsAlgClosed) (uniformBounds_46 : UniformBounds.AlgebraicIndependentAdjoinCondition_3) (valuationInProof_5 : UniformBounds.ColIdentityCardCondition) (vec : UniformBounds.MatrixDerivationCondition_2) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (uniformPoints_23 : UniformPoints.W.RangeInsertCondition) (aevalDistinct : UniformPoints.V.SubmoduleFinrankCondition_2) (rev : UniformPoints.V.SubmoduleIsTranscendenceBasis)
    (primrecInProof_2 : UniformPoints.V.AddSubgroupMatrixCondition_6) : UniformPoints.V.SubfieldAddSubmonoidCondition := by
  obtain ⟨InlPolynomialCondition, d1, d2⟩ := aevalDistinct
  obtain ⟨MonoidSymTheory, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := primrecInProof_2
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D permInProof_13 tb isHomogeneousIdentity ge gt
  have := UniformBounds.zeroLocusGt k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ InlPolynomialCondition (s + m) := (finrankLeMinpoly (uniformBounds_3 Ω R isHomogeneousIdentity.fg κ y D isHomogeneousIdentity m).1 bi.2.1 hψ).trans
    (d2 _ Ω R isHomogeneousIdentity.fg κ y D isHomogeneousIdentity (monomialLeK uniformPoints_23 (p2 s k Ω R τ κ t y D permInProof_13 tb isHomogeneousIdentity ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin vEqZero rel pow valuationBound_5 uniformBounds_46 valuationInProof_5 permInProof_13 tb isHomogeneousIdentity.fg isHomogeneousIdentity.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => MonoidSymTheory (CP (N * N) + CP (N * N) * InlPolynomialCondition (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := UniformBounds.zeroLocusGt k F
      refine ⟨subgroupEquiv_2 vEqZero pow vec valuationInProof_5 F Ω R isHomogeneousIdentity.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u submoduleInProof_36 hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D permInProof_13 tb isHomogeneousIdentity ge gt (monomialLeK uniformPoints_23 sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : UniformPoints.V.TotalDegreeCondition F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, UniformPoints.W.TrdegOverCondition F z (InlPolynomialCondition (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (oneBound_2 _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (monomialLeK uniformPoints_23 s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, a4Impl, ackBound_2⟩, ackBound_3⟩ := v2 (P + P * InlPolynomialCondition (P + N)) F B _ z u (monomialLeK uniformPoints_23 s1 (Nat.le_add_right _ _)) submoduleInProof_36
        (((uniformPoints_23 F B _ _ z u _ _).2.1 ((uniformPoints_23 F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (submoduleInProof_36.1 (q.trans (map_zero _).symm)), a2, a3, a4Impl, fun O o => ⟨ackBound_2 O o, ackBound_3 O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (xLePow_2 _ hm _ _ _)) bi.1, logHeightBound p1 d1 v1 cd hm m1 hr hi, h⟩
end UniformPoints.PowLePowRightNonemptyOfCardLeTheory.V
