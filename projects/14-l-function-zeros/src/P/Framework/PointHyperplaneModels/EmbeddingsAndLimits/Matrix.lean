module
public import P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
variable {K : Type} [Field K] {M N P : FiniteMassSubmoduleSystem.{0} K}

theorem uIdentity (A : M.Sub Unit) : (piSubspace fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (SubmoduleSystem.Sub.ext fun x => SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (arithmeticActionEqSum _ _ _).trans (by simp))

theorem arithmeticActionEqCompLeft {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    arithmeticAction W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ arithmeticAction W t :=
  LinearMap.ext fun x => funext fun k => by simp [arithmeticActionEqSum, map_sum]

def AppSubMatrixAppData.appMem (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    AppSubMatrixAppData M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  appIdentity_3 A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [SubmoduleSystem.Sub.subMatrixEq_2, SubmoduleSystem.Sub.subMatrixEq_2, Submodule.map_sup]
    rfl
  kroneckerMapApplyOneApplyEq t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← arithmeticActionEqCompLeft, Submodule.map_comp]
    rfl
  evalBoundInProof {ι} _ A B h := by
    rw [← FiniteMassSubmoduleSystem.relEqSub h, ← FiniteMassSubmoduleSystem.relEqSub (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (rel ι A B h)
  appEqBot ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [SubmoduleSystem.Sub.subEqBot_3, SubmoduleSystem.Sub.subEqBot_3, Submodule.map_bot]

section Matrix2g
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem submoduleSystemIff_4 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    SubmoduleSystem.submoduleInProof_129 A B S ≤ SubmoduleSystem.submoduleInProof_129 A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v hvImpl using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext hvImpl
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem iffSubmoduleSystemSubmodule {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ SubmoduleSystem.submoduleInProof_129 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => SubmoduleSystem.Sub.iffIffConst.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def matrixInProof_108 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem arithmeticActionIdentity_121 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => arithmeticAction M.W (matrixInProof_108 ι t) x (i, k)) = arithmeticAction M.W t fun k => x (i, k) := by
  funext k
  simp only [arithmeticActionEqSum, matrixInProof_108, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def relDistinct_32 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (FiniteMassSubmoduleSystem.relDistinct _ _)).W →ₗ[K] (M.toCompleteMeasuredSubmoduleSystem.sNeMass P Q hQP (FiniteMassSubmoduleSystem.relDistinct _ _)).W :=
  Submodule.mapQ _ _ ((arithmeticAction M.W t).restrict fun _ hx => SubmoduleSystem.Sub.iffIffConst.1 hA (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hx, rfl⟩))
    fun _ hx => SubmoduleSystem.Sub.iffIffConst.1 hB (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hx, rfl⟩)

theorem submoduleSystemIff_3 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : AppSubMatrixAppData (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (FiniteMassSubmoduleSystem.relDistinct _ _)) (M.toCompleteMeasuredSubmoduleSystem.sNeMass P Q hQP (FiniteMassSubmoduleSystem.relDistinct _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ SubmoduleSystem.submoduleInProof_129 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ SubmoduleSystem.submoduleInProof_129 A B T.1, ((fun k => x ((), k)) - arithmeticAction M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := relDistinct_32 hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ SubmoduleSystem.submoduleInProof_129 P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ SubmoduleSystem.submoduleInProof_129 A B S, ∀ i, ((fun k => x (i, k)) - arithmeticAction M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v hvImpl using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext hvImpl
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (SubmoduleSystem.Sub.iffIffConst.1 hQP (hxy i)) (SubmoduleSystem.Sub.iffIffConst.1 hA (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (FiniteMassSubmoduleSystem.relDistinct _ _)).Sub ι),
      SubmoduleSystem.submoduleInProof_129 P Q (S.1.map (F.compLeft ι)) = ((CompleteMeasuredSubmoduleSystem.lift S).map (matrixInProof_108 ι t) ⊔ Q.mvPolynomialIffEval ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - arithmeticAction M.W (matrixInProof_108 ι t) y) (i, k)) = (fun k => x (i, k)) - arithmeticAction M.W t fun k => y (i, k) :=
      fun y i => by rw [← arithmeticActionIdentity_121]; rfl
    rw [key, SubmoduleSystem.Sub.subMatrixEq_2, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, SubmoduleSystem.Sub.specIffTop.2 ⟨y, hy, rfl⟩, _, SubmoduleSystem.Sub.subIff_7.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ SubmoduleSystem.Sub.subIff_7.1 hq i)⟩
  refine ⟨AppSubMatrixAppData.appMem F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [CompleteMeasuredSubmoduleSystem.relIdentity_23]
  calc _ = M.rel ((CompleteMeasuredSubmoduleSystem.lift S).map (matrixInProof_108 ι t) ⊔ Q.mvPolynomialIffEval ι) ((CompleteMeasuredSubmoduleSystem.lift T).map (matrixInProof_108 ι t) ⊔ Q.mvPolynomialIffEval ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.relLeENNReal _ _ _).trans (M.relBound_5 _ _ _)
end Matrix2g

end ArithmeticProofFramework.BinaryForms
