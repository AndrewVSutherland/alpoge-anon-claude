module
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework

def sizeCarrier_5 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (MixedAlphabetIndex.finrankBound 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem artinLSeriesEq_10 (ω : SampleSpace MixedAlphabetIndex) {n n' : MixedAlphabetIndex} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem unpairIdentity_4 (m : MixedAlphabetIndex) : Nat.unpair (MixedAlphabetIndex.supIdentity 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem supIdentityEqN {n : MixedAlphabetIndex} (h : (Nat.unpair n.2).1 = 0) : MixedAlphabetIndex.supIdentity 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem finrankBoundIdentity_52 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) : MixedAlphabetIndex.finrankBound 0 (sizeCarrier_5 g ω) = g (MixedAlphabetIndex.finrankBound 0 ω) := by
  funext m
  apply Fin.ext
  show ((sizeCarrier_5 g ω (MixedAlphabetIndex.supIdentity 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (MixedAlphabetIndex.supIdentity 0 m).2).1 = 0 := by rw [unpairIdentity_4]
  unfold sizeCarrier_5
  rw [if_pos h0]
  exact artinLSeriesEq_10 _ (by rw [unpairIdentity_4]; rfl)

theorem sizeCarrierIdentity_6 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (h : (Nat.unpair n.2).1 ≠ 0) :
    sizeCarrier_5 g ω n = ω n := by
  unfold sizeCarrier_5
  rw [if_neg h]

theorem sizeCarrierEqFinrankBound (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (h : (Nat.unpair n.2).1 = 0) :
    (sizeCarrier_5 g ω n : ℕ) = (g (MixedAlphabetIndex.finrankBound 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((MixedAlphabetIndex.finrankBound 0 (sizeCarrier_5 g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (MixedAlphabetIndex.finrankBound 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [finrankBoundIdentity_52]
  rw [← this]
  exact artinLSeriesEq_10 _ (supIdentityEqN h).symm

theorem sizeCarrierIdentity_5 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) (hg : g (MixedAlphabetIndex.finrankBound 0 ω) = MixedAlphabetIndex.finrankBound 0 ω) :
    sizeCarrier_5 g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [sizeCarrierEqFinrankBound g ω h, hg]
    exact artinLSeriesEq_10 _ (supIdentityEqN h)
  · exact sizeCarrierIdentity_6 g ω h

theorem sizeCarrierIdentity_7 (g g' : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) :
    sizeCarrier_5 g (sizeCarrier_5 g' ω) = sizeCarrier_5 (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [sizeCarrierEqFinrankBound _ _ h, sizeCarrierEqFinrankBound _ _ h, finrankBoundIdentity_52]
    rfl
  · rw [sizeCarrierIdentity_6 _ _ h, sizeCarrierIdentity_6 _ _ h, sizeCarrierIdentity_6 _ _ h]

theorem iffElimCondition {J : Finset MixedAlphabetIndex} {a b : SampleSpace MixedAlphabetIndex} : (outsidePartition J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : SampleSpace MixedAlphabetIndex) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : SampleSpace MixedAlphabetIndex) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem valuationBoundIff {J : Finset MixedAlphabetIndex} {a b : SampleSpace MixedAlphabetIndex} : (coordinatePartition J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : SampleSpace MixedAlphabetIndex) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : SampleSpace MixedAlphabetIndex) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem sizeCarrierIdentity_8 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) : sizeCarrier_5 g⁻¹ (sizeCarrier_5 g ω) = ω := by
  rw [sizeCarrierIdentity_7]
  apply sizeCarrierIdentity_5
  rw [inv_mul_cancel]
  rfl

theorem sizeCarrierIdentity_4 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (ω : SampleSpace MixedAlphabetIndex) : sizeCarrier_5 g (sizeCarrier_5 g⁻¹ ω) = ω := by
  rw [sizeCarrierIdentity_7]
  apply sizeCarrierIdentity_5
  rw [mul_inv_cancel]
  rfl

def equivPerm_14 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) : Equiv.Perm (SampleSpace MixedAlphabetIndex) :=
  ⟨sizeCarrier_5 g, sizeCarrier_5 g⁻¹, sizeCarrierIdentity_8 g, sizeCarrierIdentity_4 g⟩

theorem equivPermEqOne_2 : equivPerm_14 1 = 1 := by
  ext ω n
  exact congrArg (fun x : SampleSpace MixedAlphabetIndex => (x n : ℕ)) (sizeCarrierIdentity_5 1 ω rfl)

theorem equivPermIdentity_43 (g g' : Equiv.Perm (SampleSpace MixedAlphabetIndex)) : equivPerm_14 (g * g') = equivPerm_14 g * equivPerm_14 g' := by
  ext ω n
  show (sizeCarrier_5 (g * g') ω n : ℕ) = (sizeCarrier_5 g (sizeCarrier_5 g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [sizeCarrierEqFinrankBound _ _ h, sizeCarrierEqFinrankBound _ _ h, finrankBoundIdentity_52]
    rfl
  · rw [sizeCarrierIdentity_6 _ _ h, sizeCarrierIdentity_6 _ _ h, sizeCarrierIdentity_6 _ _ h]

theorem renamingEquivPerm_4 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {I : Finset MixedAlphabetIndex} (hg : Renaming g I) :
    Renaming (equivPerm_14 g) (I.image (MixedAlphabetIndex.supIdentity 0)) := by
  refine ⟨fun ω => iffElimCondition.2 fun n hn => ?_, fun ω ω' hω => valuationBoundIff.2 fun n hn => ?_⟩
  · show sizeCarrier_5 g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, supIdentityEqN h⟩)
      apply Fin.ext
      rw [sizeCarrierEqFinrankBound g ω h, iffElimCondition.1 (hg.1 (MixedAlphabetIndex.finrankBound 0 ω)) _ hm]
      exact artinLSeriesEq_10 _ (supIdentityEqN h)
    · exact sizeCarrierIdentity_6 g ω h
  · show sizeCarrier_5 g ω n = sizeCarrier_5 g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (MixedAlphabetIndex.supIdentity 0 m).2).1 = 0 := by rw [unpairIdentity_4]
    have hres : (coordinatePartition I) (MixedAlphabetIndex.finrankBound 0 ω) (MixedAlphabetIndex.finrankBound 0 ω') :=
      valuationBoundIff.2 fun m' hm' => valuationBoundIff.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := valuationBoundIff.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [sizeCarrierEqFinrankBound g ω h0, sizeCarrierEqFinrankBound g ω' h0]
    have hmm : ((MixedAlphabetIndex.supIdentity 0 m).1, (Nat.unpair (MixedAlphabetIndex.supIdentity 0 m).2).2) = m := by rw [unpairIdentity_4]; rfl
    rw [artinLSeriesEq_10 _ hmm, artinLSeriesEq_10 _ hmm, hgm m hm]

theorem renamingConditionEquivPerm (g : renamingGroup MixedAlphabetIndex) : IsRenaming (equivPerm_14 g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, renamingEquivPerm_4 hI⟩

def supIdentity : renamingGroup MixedAlphabetIndex →* renamingGroup MixedAlphabetIndex where
  toFun g := ⟨equivPerm_14 g.1, renamingConditionEquivPerm g⟩
  map_one' := Subtype.ext equivPermEqOne_2
  map_mul' g g' := Subtype.ext (equivPermIdentity_43 g.1 g'.1)

theorem supIdentityEqFinrankBound (g : renamingGroup MixedAlphabetIndex) (ω : SampleSpace MixedAlphabetIndex) (m : MixedAlphabetIndex) :
    ((supIdentity g).1 ω (MixedAlphabetIndex.supIdentity 0 m) : ℕ) = (g.1 (MixedAlphabetIndex.finrankBound 0 ω) m : ℕ) := by
  have := congrArg (fun x : SampleSpace MixedAlphabetIndex => (x m : ℕ)) (finrankBoundIdentity_52 g.1 ω)
  exact this

theorem supIdentityIdentity_30 (g : renamingGroup MixedAlphabetIndex) (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (hn : ∀ m, MixedAlphabetIndex.supIdentity 0 m ≠ n) :
    (supIdentity g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (supIdentityEqN h)
  exact sizeCarrierIdentity_6 g.1 ω h

theorem mulEqSupIdentity {I : Finset MixedAlphabetIndex} {g : renamingGroup MixedAlphabetIndex} (hg : Renaming g.1 I) (σ : Equiv.Perm MixedAlphabetIndex) (s : renamingGroup MixedAlphabetIndex)
    (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n) :
    s * g * s⁻¹ = supIdentity g := by
  have hsi : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (sizeCarrier_5 g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : MixedAlphabetIndex.supIdentity 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, unpairIdentity_4]
    have sinInProof_4 : (coordinatePartition I) (s.1⁻¹ ω) (MixedAlphabetIndex.finrankBound 0 ω) := valuationBoundIff.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := valuationBoundIff.1 (hg.2 _ _ sinInProof_4) _ hI
    rw [hg', sizeCarrierEqFinrankBound g.1 ω h0]
    exact artinLSeriesEq_10 _ (MixedAlphabetIndex.supIdentityIff (hn.trans (supIdentityEqN h0).symm)).2
  ·
    rw [iffElimCondition.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, supIdentityEqN h0])
        rw [this]; exact hm
      rw [sizeCarrierEqFinrankBound g.1 ω h0, iffElimCondition.1 (hg.1 (MixedAlphabetIndex.finrankBound 0 ω)) _ hm]
      exact artinLSeriesEq_10 _ (supIdentityEqN h0).symm
    · rw [sizeCarrierIdentity_6 g.1 ω h0]

def AtTopHQCondition (I : Finset MixedAlphabetIndex) : Prop := ∀ n ∈ I, ∀ m, MixedAlphabetIndex.supIdentity 0 m ≠ n

end ArtinLSeries.PlaceApproximation
