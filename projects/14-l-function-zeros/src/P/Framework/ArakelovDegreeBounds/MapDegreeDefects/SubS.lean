module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.IffEquivIdentity

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def subsemiringDep (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, reindexSubspace e S = S'

theorem sIdentityEq_4 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : reindexSubspace e S = S' := by
  refine sIdentity_6 fun x => ?_
  rw [iffSub]
  exact h x

theorem iffIffSub_6 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : reindexSubspace e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (iffSub e S x).symm

theorem subsemiringDep.reflImpl (S : A.M.Sub ι) : subsemiringDep S S := ⟨Equiv.refl ι, sIdentityEq_4 _ fun _ => Iff.rfl⟩

theorem subsemiringDep.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') : subsemiringDep S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, sIdentityEq_4 _ fun x => ?_⟩
  have key := iffIffSub_6 he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem subsemiringDep.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : subsemiringDep S S') (h' : subsemiringDep S' S'') :
    subsemiringDep S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, sIdentityEq_4 _ fun x => (iffIffSub_6 he fun k => x (f k)).trans (iffIffSub_6 hf x)⟩

theorem subsemiringDep.subInProof_5 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : subsemiringDep S S') (h' : subsemiringDep T T') :
    subsemiringDep (directSumSubspace S T) (directSumSubspace S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, sIdentityEq_4 _ fun x => ?_⟩
  simp only [inlIff, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (iffIffSub_6 he fun k => x (.inl k)) (iffIffSub_6 hf fun k => x (.inr k))

theorem subsemiringDep.existsMatrixDiagonal {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') (n : ℕ) : subsemiringDep (existsMatrixDiagonal n S) (existsMatrixDiagonal n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), sIdentityEq_4 _ fun x => ?_⟩
  simp only [submoduleSystemIff, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => iffIffSub_6 he fun k => x (k, j)

theorem subsemiringDep_14 (S : A.M.Sub ι) (T : A.M.Sub κ) : subsemiringDep (directSumSubspace S T) (directSumSubspace T S) := ⟨Equiv.sumComm ι κ, sIdentityEq_4 _ fun x => by simp [inlIff, and_comm]⟩

theorem subsemiringDep_13 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    subsemiringDep (directSumSubspace (directSumSubspace S T) V) (directSumSubspace S (directSumSubspace T V)) := ⟨Equiv.sumAssoc ι κ μ, sIdentityEq_4 _ fun x => by simp [inlIff, and_assoc]⟩

theorem subsemiringDep_15 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : subsemiringDep (directSumSubspace S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, sIdentityEq_4 _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [inlIff, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem subsemiringDep_19 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    subsemiringDep (existsMatrixDiagonal n (directSumSubspace S T)) (directSumSubspace (existsMatrixDiagonal n S) (existsMatrixDiagonal n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), sIdentityEq_4 _ fun x => by
  simp [existsMatrixDiagonal, submoduleSystemIff, inlIff, forall_and]⟩

theorem sIdentityForallCommGt (n : ℕ) (U : ι → A.M.Sub Unit) :
    existsMatrixDiagonal n (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun p : ι × Fin n => U p.1 := by
  refine sIdentity_6 fun x => ?_
  simp only [existsMatrixDiagonal, submoduleSystemIff, iffEquivIdentity, Prod.forall]
  exact forall_comm

theorem subsemiringDep_17 (m n : ℕ) (S : A.M.Sub ι) : subsemiringDep (existsMatrixDiagonal m (existsMatrixDiagonal n S)) (existsMatrixDiagonal (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    sIdentityEq_4 _ fun x => ?_⟩
  simp only [existsMatrixDiagonal, submoduleSystemIff, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def toFunElim_2 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem submoduleSystemIdentity_27 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    reindexSubspace (toFunElim_2 ι n) (directSumSubspace (S 0) (SubmoduleSystem.Sub.pi fun j : Fin n => S j.succ)) = SubmoduleSystem.Sub.pi S := by
  refine sIdentity_6 fun x => ?_
  simp only [iffSub, inlIff, submoduleSystemIff, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem subsemiringDep_18 (n : ℕ) (S : A.M.Sub ι) : subsemiringDep (directSumSubspace S (existsMatrixDiagonal n S)) (existsMatrixDiagonal (n + 1) S) := ⟨toFunElim_2 ι n, submoduleSystemIdentity_27 fun _ => S⟩

theorem submoduleSystemIdentity_12 {t : Matrix κ ι ℚ} (ht : Function.Injective (arithmeticAction A.M.W t)) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map t S : A.M.Sub κ) = FiniteMassSubmoduleSystem.rank S := by
  have hk : SubmoduleSystem.Sub.comap t (⊥ : A.M.Sub κ) = ⊥ := sIdentity_6 fun x => by
    rw [submoduleSystemIffArithmeticAction, subIff_3, subIff_3]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t S, hk, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem subsemiringDep.relIdentity_11 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') : FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank S' := by
  obtain ⟨e, rfl⟩ := h
  refine (submoduleSystemIdentity_12 (fun x y hxy => ?_) S).symm
  rw [arithmeticActionIdentity_15, arithmeticActionIdentity_15] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem valueEqZero_666 [IsEmpty ι] (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank S = 0 := by
  have hS : S = ⊥ := sIdentity_6 fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, FiniteMassSubmoduleSystem.rank_bot]

theorem submoduleSystemEqSum_5 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × Fin n)) = ∑ j, FiniteMassSubmoduleSystem.rank (S j) := FiniteMassSubmoduleSystem.submoduleSystemEqSum S

theorem mulIdentity_209 (n : ℕ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (existsMatrixDiagonal n S) = n * FiniteMassSubmoduleSystem.rank S := by
  rw [existsMatrixDiagonal, FiniteMassSubmoduleSystem.submoduleSystemEqSum]
  simp

theorem sumIdentity_7 (U : ι → A.M.Sub Unit) : FiniteMassSubmoduleSystem.rank (BinaryForms.piSubspace U) = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
  rw [equivIdentity_4, ← subsemiringDep.relIdentity_11 ⟨Equiv.uniqueProd ι Unit, rfl⟩, FiniteMassSubmoduleSystem.submoduleSystemEqSum]

theorem flatIdentity_3 (S : A.M.Sub (ι ⊕ κ)) : FiniteMassSubmoduleSystem.rank (flat S) + FiniteMassSubmoduleSystem.rank (firstProjection S) = FiniteMassSubmoduleSystem.rank S := by
  have hkerImpl : S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (projLeftMatrix ι κ)) ⊥ = SubmoduleSystem.Sub.map (intMatrixCast ℚ (inclRightMatrix ι κ)) (flat S) := by
    refine sIdentity_6 fun x => ?_
    rw [iffIff, submoduleSystemIffArithmeticAction, arithmeticActionEqInl, subIff_3, specIffTop]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [flatIffElim, hx']
        exact hx
      · rw [arithmeticActionCastRingHom, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [flatIffElim] at hy
      rw [arithmeticActionCastRingHom]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ))) := fun y y' hyyImpl => by
    rw [arithmeticActionCastRingHom, arithmeticActionCastRingHom] at hyyImpl
    funext k
    exact congrFun hyyImpl (.inr k)
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (projLeftMatrix ι κ)) S, hkerImpl, submoduleSystemIdentity_12 hinj, add_comm]

omit [Fintype κ] in
theorem arithmeticActionIdentity (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    arithmeticAction A.M.W (s * t) x = arithmeticAction A.M.W s (arithmeticAction A.M.W t x) := ArithmeticProofFramework.arithmeticActionIdentity s t x

theorem injectiveArithmeticAction_2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (arithmeticAction A.M.W (intMatrixCast ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (intMatrixCast ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have hgzImpl : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, intMatrixCast, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hz0Impl : z = 0 := hg (hgzImpl.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [hz0Impl, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have hb0Impl : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left hb0Impl
  have hinj : Function.Injective (Matrix.toLin' (intMatrixCast ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * intMatrixCast ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (intMatrixCast ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (arithmeticAction A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← ArithmeticProofFramework.arithmeticActionIdentity, ← ArithmeticProofFramework.arithmeticActionIdentity, hs, ArithmeticProofFramework.arithmeticActionEqEval, ArithmeticProofFramework.arithmeticActionEqEval] at key

theorem evalDistinctIdentity_2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (rationalImage g S) = FiniteMassSubmoduleSystem.rank S := submoduleSystemIdentity_12 (injectiveArithmeticAction_2 hg) S

theorem binEntropyNonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (FiniteMassSubmoduleSystem.rank U) := by
  have h0 : 0 ≤ FiniteMassSubmoduleSystem.rank U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass]
  simp

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
