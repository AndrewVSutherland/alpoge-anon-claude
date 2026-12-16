module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem relDistinct_2 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨relDistinct_3 hS, (relIff (T.scale_mem_C φ _ hSSIdentityMem)).1 (hSTendstoMem φ
    ((relIff hSSIdentityMem).2 (by rw [T.relEqZero_2]; exact ENNReal.zero_ne_top)))⟩) (T.relBound_2 S (T.o.pow ι) _)

theorem eNNRealToRealMonoLe (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relDistinct_2 hS' φ) (T.relBound_3 h _)

theorem hSLe (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.localRank S ≤ T.localRank S' := eNNRealToRealMonoLe hS' h 1

theorem inrBoundEqS (hS : T.IsPure S) : T.inrBound S = S := le_antisymm (inrBoundBound_2 hS.1 hS le_rfl) (inrBoundBound hS.1 hS.2.1).2.1

theorem monoIdentityLe (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (monoIdentity t h).trans (arithmeticActionSumMemLe t _)

theorem relBound_51 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.normLeN S φ ≤ (T.rel S (T.subInProof φ S')).toReal + T.normLeN S' φ := by
  have h₁ : T.rel S (T.subInProof φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (relDistinct_2 hS φ) (T.relBound S le_sup_right)
  unfold ClosedSubmoduleSystem.normLeN
  rw [← ENNReal.toReal_add h₁ (relDistinct_2 hS' φ)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, relDistinct_2 hS' φ⟩) ?_
  exact (T.relBound_2 _ (T.subInProof φ S') _).trans_eq (by rw [ClosedSubmoduleSystem.subInProof, T.relIdentity])

theorem tendstoGt_32 {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.IsPure (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.normLeN (A x) φ) l (𝓝 (T.normLeN S φ))) :
    T.IsPure S ∧ Tendsto (fun x => T.localRank (A x)) l (𝓝 (T.localRank S)) := by
  have hr : Tendsto (fun x => T.localRank (A x)) l (𝓝 (T.localRank S)) := h 1
  refine ⟨(mulIdentity_63 hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, hr⟩
  have e : ∀ x, T.normLeN (A x) φ = φ * T.localRank (A x) := fun x => (mulIdentity_63 (hA x).1 (hA x).2.1).1 (hA x) φ hφ
  simpa only [e] using hr.const_mul φ

theorem tendstoBound_20 {A : ℕ → T.Sub ι} (hA : ∀ n, T.IsPure (A n)) (mono : Monotone A) :
    ∃ S, T.IsPure S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.localRank (A n)) atTop (𝓝 (T.localRank S)) := by
  obtain ⟨⟨hS, up, least⟩, lim⟩ := rangeGtRel_2 (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun t => (hA _).1)
    (mono.comp Nat.floor_mono) hSSIdentityMem fun t => (hA _).2.1
  set S := T.subInProof_81 (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have hA' : ∀ n, A n ≤ S := fun n => by simpa using up _ ⟨(n : ℝ≥0), rfl⟩
  have ho : S ≤ T.o.pow ι := least _ hSSIdentityMem (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (tendstoGt_32 hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel S (T.subInProof φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub r)
    tendsto_const_nhds (fun n => by linarith [relBound_51 hS (hA n).1 φ]) (fun n => eNNRealToRealMonoLe hS (hA' n) φ)

theorem tendstoBound_21 {A : ℕ → T.Sub ι} (hA : ∀ n, T.IsPure (A n)) (anti : Antitone A) :
    ∃ S, T.IsPure S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.localRank (A n)) atTop (𝓝 (T.localRank S)) := by
  obtain ⟨⟨hS, low, -⟩, lim⟩ := rangeGtRel (A := fun t : ℝ => A ⌊t⌋₊) (fun t => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.subInProof_56 (Set.range fun t : ℝ => A ⌊t⌋₊)
  have hA' : ∀ n, S ≤ A n := fun n => by simpa using low _ ⟨(n : ℝ), rfl⟩
  have ho : S ≤ T.o.pow ι := (hA' 0).trans (hA 0).2.1
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (tendstoGt_32 hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel (A n) (T.subInProof φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using r.add (tendsto_const_nhds (x := T.normLeN S φ)))
    (fun n => eNNRealToRealMonoLe (hA n).1 (hA' n) φ)
    (fun n => relBound_51 (hA n).1 hS φ)

variable (T ι) in
def SubCarrier : Type := {S : T.Sub ι // T.IsPure S}

def subCarrier_2 (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : SubCarrier T ι := ⟨T.inrBound S, (inrBoundBound hS ho).1⟩

instance : SemilatticeInf (SubCarrier T ι) := Subtype.semilatticeInf fun _ _ => IsPure.degreeOfLeN

theorem sLeSubCarrier (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (subCarrier_2 S hS ho).1 := (inrBoundBound hS ho).2.1

instance : Lattice (SubCarrier T ι) where
  sup X Y := subCarrier_2 (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (sLeSubCarrier _ _)
  le_sup_right _ _ := le_sup_right.trans (sLeSubCarrier _ _)
  sup_le X Y Z h h' := inrBoundBound_2 ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (SubCarrier T ι))

theorem addIdentity_152 (X Y : SubCarrier T ι) : T.localRank (X ⊔ Y).1 + T.localRank (X ⊓ Y).1 = T.localRank X.1 + T.localRank Y.1 := by
  have := inrBoundIdentity_3 X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [inrBoundEqS X.2, inrBoundEqS Y.2, inrBoundEqS (X.2.degreeOfLeN Y.2)] at this

theorem strictMonoGt : StrictMono fun X : SubCarrier T ι => T.localRank X.1 := fun X Y h =>
  (hSLe Y.2.1 h.le).lt_of_ne fun e => h.ne (Subtype.ext (X.2.sIdentity_3 Y.2 h.le e.ge))

instance : RealValuedLattice (SubCarrier T ι) where
  val X := T.localRank X.1
  val_sup_add_val_inf := addIdentity_152
  strict := strictMonoGt
  up A h _ := (tendstoBound_20 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (tendstoBound_21 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def subCarrier (t : Matrix κ ι ℤ) (X : SubCarrier T ι) : SubCarrier T κ :=
  subCarrier_2 (X.1.map t) (T.map_mem_C t _ X.2.1) (monoIdentityLe t X.2.2.1)

theorem monotoneSubCarrier (t : Matrix κ ι ℤ) : Monotone (subCarrier (T := T) t) := fun X Y h =>
  inrBoundBound_2 (T.map_mem_C t _ X.2.1) (subCarrier t Y).2 ((monoIdentity t h).trans (sLeSubCarrier _ _))

theorem inrBoundIdentity_8 (hS : T.IsPure S) (t : Matrix κ ι ℤ) :
    T.localRank S = T.localRank (T.inrBound (S.map t)) + T.localRank (S ⊓ Sub.comap t ⊥) := by
  have := inrBoundIdentity_2 t hS.1 hS.2.1
  rwa [inrBoundEqS hS, inrBoundEqS (hS.comapSubmodule_2 t subEqZero_3.1)] at this

theorem subCarrierBound (t : Matrix κ ι ℤ) (X Y : SubCarrier T ι) : RealValuedLattice.rankDistance (subCarrier t X) (subCarrier t Y) ≤ RealValuedLattice.rankDistance X Y := by
  refine RealValuedLattice.subLeSubLeMapSupLe (monotoneSubCarrier t) (fun a b h => ?_) X Y
  have hk : T.localRank (b.1 ⊓ Sub.comap t ⊥) ≤ T.localRank (a.1 ⊓ Sub.comap t ⊥) :=
    hSLe (a.2.comapSubmodule_2 t subEqZero_3.1).1 (inf_le_inf_right _ h)
  show T.localRank (T.inrBound _) - T.localRank (T.inrBound _) ≤ T.localRank a.1 - T.localRank b.1
  linarith [inrBoundIdentity_8 a.2 t, inrBoundIdentity_8 b.2 t]

end InfAssocFromRowsTheory
end ArithmeticProofFramework
