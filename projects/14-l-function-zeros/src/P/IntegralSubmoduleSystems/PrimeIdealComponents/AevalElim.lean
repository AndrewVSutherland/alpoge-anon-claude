module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.OrderIsoIso

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

theorem valueEqZero_819 (N : FiniteMassSubmoduleSystem.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) {a : O} (ha : a ∈ 𝔓)
    (x : N.W) : a • x = 0 := by
  have hx : (fun _ : Unit => a • x) ∈ ((⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a)).1 := by
    refine Submodule.mem_map.2 ⟨fun _ => x, Submodule.mem_top, ?_⟩
    funext k
    simp [arithmeticActionEqSum]
  rw [h a ha] at hx
  change _ ∈ (⊥ : Submodule O (Unit → N.W)) at hx
  exact congrFun ((Submodule.mem_bot O).1 hx) ()

theorem existsKillSubmoduleSystem (N : FiniteMassSubmoduleSystem.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) :
    ∃ N' : FiniteMassSubmoduleSystem.{0} (O ⧸ 𝔓), Nonempty (FiniteMassSubmoduleSystem.AppSubMatrixDistribSMulData N N') := by
  have hT : Module.IsTorsionBySet O N.W (𝔓 : Set O) := fun x a => valueEqZero_819 N h a.2 x
  letI : Module (O ⧸ 𝔓) N.W := hT.module
  haveI : IsScalarTower O (O ⧸ 𝔓) N.W := ⟨fun a s x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x⟩
  haveI : SMulCommClass (O ⧸ 𝔓) O N.W := ⟨fun s a x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change b • (a • x) = a • (b • x)
    exact smul_comm b a x⟩
  have hdefImpl : ∀ s : O ⧸ 𝔓, N.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap O N.W s) := by
    intro s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e : DistribSMul.toLinearMap O N.W (Ideal.Quotient.mk 𝔓 b) =
        algebraMap O (Module.End O N.W) b := by
      ext x
      rw [Module.algebraMap_end_apply, ← Ideal.Quotient.algebraMap_eq]
      exact algebraMap_smul (O ⧸ 𝔓) b x
    rw [e]
    exact SubmoduleSystem.algebraMapEnd_2 (M := N.toSubmoduleSystem) b
  have hact : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι O) (y : ι → N.W),
      arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = arithmeticAction N.W t y := by
    intro ι κ _ t y
    funext k
    simp only [arithmeticActionEqSum, Matrix.map_apply, algebraMap_smul]
  let up : ∀ {ι : Type}, Submodule O (ι → N.W) → Submodule (O ⧸ 𝔓) (ι → N.W) := fun A =>
    { carrier := A
      add_mem' := A.add_mem
      zero_mem' := A.zero_mem
      smul_mem' := fun s x hx => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact A.smul_mem b hx }
  have hres : ∀ {ι : Type} (A : Submodule O (ι → N.W)), (up A).restrictScalars O = A :=
    fun A => Submodule.ext fun _ => Iff.rfl
  let e : ∀ (ι : Type) [Fintype ι], N.Sub ι ≃o (FiniteMassSubmoduleSystem.submoduleSystemRel N hdefImpl).Sub ι := fun ι _ =>
    { toFun := fun A => ⟨up A.1, by change (up A.1).restrictScalars O ∈ N.D ι; rw [hres]; exact A.2⟩
      invFun := fun B => FiniteMassSubmoduleSystem.subInProof_135 N hdefImpl B
      left_inv := fun A => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      right_inv := fun B => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      map_rel_iff' := ⟨fun hle _ hx => hle hx, fun hle _ hx => hle hx⟩ }
  refine ⟨FiniteMassSubmoduleSystem.submoduleSystemRel N hdefImpl, ⟨{ app := e, hSubGt := ?_, kroneckerMapApplyOneApplyEq := ?_, hAppIdentity := ?_ }⟩⟩
  · intro ι _ A
    have h1 : FiniteMassSubmoduleSystem.subInProof_135 N hdefImpl (e ι A) = A := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
    change (N.rel (FiniteMassSubmoduleSystem.subInProof_135 N hdefImpl (e ι A)) (FiniteMassSubmoduleSystem.subInProof_135 N hdefImpl ⊥)).toReal = (N.rel A ⊥).toReal
    rw [h1]
    exact congrArg (fun X => (N.rel A X).toReal) (Subtype.ext (Submodule.ext fun _ => Iff.rfl))
  · intro ι κ _ _ t A
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ A.1.map (arithmeticAction N.W t) ↔ x ∈ (up A.1).map (arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change (∃ y, y ∈ A.1 ∧ arithmeticAction N.W t y = x) ↔
      ∃ y, y ∈ A.1 ∧ arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = x
    simp only [hact]
  · intro ι κ _ _ t B
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ B.1.comap (arithmeticAction N.W t) ↔ x ∈ (up B.1).comap (arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change arithmeticAction N.W t x ∈ B.1 ↔ arithmeticAction N.W (t.map (algebraMap O (O ⧸ 𝔓))) x ∈ up B.1
    exact Iff.of_eq (congrArg (fun y => y ∈ B.1) (hact t x).symm)

theorem PairConditionAboveSubOrderIsoData.aevalElim {B : PairCondition 𝔽 O M P 𝔓} (l : PairConditionAboveSubOrderIsoData B) :
    ∀ a ∈ 𝔓, (⊤ : l.N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥ := by
  intro a ha
  have hrange : ∀ X : l.N.Sub Unit, l.above X ∈ B.T.C Unit ∧ ToOrderEmbeddingOfMapLEIffTheory.low B.T Unit ≤ l.above X ∧
      l.above X ≤ B.T.o.pow Unit := fun X => (l.range (l.above X)).1 ⟨X, rfl⟩
  have hbot : l.above (⊥ : l.N.Sub Unit) = ToOrderEmbeddingOfMapLEIffTheory.low B.T Unit := by
    obtain ⟨X₀, hValuationIdentity_3⟩ := (l.range (ToOrderEmbeddingOfMapLEIffTheory.low B.T Unit)).2
      ⟨ToOrderEmbeddingOfMapLEIffTheory.lowMembership, le_rfl, ToOrderEmbeddingOfMapLEIffTheory.lowBound⟩
    refine le_antisymm ?_ (hrange ⊥).2.1
    rw [← hValuationIdentity_3]
    exact l.above.monotone bot_le
  apply l.above.injective
  rw [hbot, l.map]
  refine sup_eq_right.2 ?_
  by_cases h0 : a = 0
  · subst h0
    have hz : ((B.iso Unit).symm (l.above ⊤)).map (Matrix.of fun _ _ : Unit => (0 : O)) = ⊥ := by
      refine Subtype.ext ?_
      change Submodule.map (arithmeticAction _ (0 : Matrix Unit Unit O)) _ = ⊥
      rw [arithmeticActionEqZero_2, Submodule.map_zero]
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [hz, (B.iso Unit).map_bot]
    exact bot_le
  · have ht : (Matrix.of fun _ _ : Unit => a) = a • (1 : Matrix Unit Unit O) := by
      ext ⟨⟩ ⟨⟩
      simp
    have hvalImpl : 1 ≤ B.val a := (B.algebraMapInProof_8 a h0 1).1 (by simpa using ha)
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [ht, B.scalar a h0 _ (hrange ⊤).1]
    calc B.T.scale (B.val a : ℝ) (l.above ⊤) ≤ B.T.scale 1 (l.above ⊤) :=
          ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by exact_mod_cast hvalImpl) (hrange ⊤).1
      _ ≤ B.T.scale 1 (B.T.o.pow Unit) :=
          (ClosedSubmoduleSystem.monotoneInProof 1 (hrange ⊤).1 ClosedSubmoduleSystem.hSSIdentityMem).2 (hrange ⊤).2.2

end ArtinLSeries.PlaceApproximation
