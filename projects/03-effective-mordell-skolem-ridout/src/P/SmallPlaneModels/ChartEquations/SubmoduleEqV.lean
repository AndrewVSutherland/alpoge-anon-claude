module
public import P.SmallPlaneModels.ChartEquations.FinrankIdentity
public import P.SmallPlaneModels.ChartEquations.Subgroup

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open IntermediateField Module

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]

variable (F K k L) in
theorem actEqAlgebraMap : ∃ act : (k ≃ₐ[F] k) →* (L ≃ₐ[K] L),
    ∀ (s : k ≃ₐ[F] k) (c : k), act s (algebraMap k L c) = algebraMap k L (s c) := by
  let φ (s : k ≃ₐ[F] k) : L →ₐ[K] L :=
    ⟨(Algebra.pushoutDesc L (IsScalarTower.toAlgHom F K L)
      ((IsScalarTower.toAlgHom F k L).comp s.toAlgHom) fun _ _ => mul_comm _ _).toRingHom,
      fun x => Algebra.pushoutDesc_left (R := F) (R' := k) L _ _ _ x⟩
  have hφ (s : k ≃ₐ[F] k) (c : k) : φ s (algebraMap k L c) = algebraMap k L (s c) :=
    (Algebra.pushoutDesc_right (R := F) (S := K) L (IsScalarTower.toAlgHom F K L)
      ((IsScalarTower.toAlgHom F k L).comp s.toAlgHom) (fun _ _ => mul_comm _ _) c :)
  have ext (f g : L →ₐ[K] L) (h : ∀ c, f (algebraMap k L c) = g (algebraMap k L c)) : f = g :=
    AlgHom.restrictScalars_injective F <| Algebra.IsPushout.algHom_ext (R := F) (S := K) (R' := k) (S' := L)
      (h₁ := AlgHom.ext fun c => h c) (h₂ := AlgHom.ext fun x => by simp)
  have hmul (s t : k ≃ₐ[F] k) : φ (s * t) = (φ s).comp (φ t) :=
    ext _ _ fun c => by simp only [hφ, AlgHom.comp_apply, AlgEquiv.mul_apply]
  have honeImpl : φ 1 = AlgHom.id K L := ext _ _ fun c => by simp only [hφ, AlgEquiv.one_apply, AlgHom.id_apply]
  have inv (s : k ≃ₐ[F] k) : (φ s).comp (φ s⁻¹) = AlgHom.id K L := by rw [← hmul, mul_inv_cancel, honeImpl]
  have inv' (s : k ≃ₐ[F] k) : (φ s⁻¹).comp (φ s) = AlgHom.id K L := by rw [← hmul, inv_mul_cancel, honeImpl]
  exact ⟨{ toFun s := AlgEquiv.ofAlgHom (φ s) (φ s⁻¹) (inv s) (inv' s)
           map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun honeImpl x
           map_mul' s t := AlgEquiv.ext fun x => DFunLike.congr_fun (hmul s t) x }, hφ⟩

variable (F K k L) in
private noncomputable def basisOfVectorSpaceIndex : Module.Basis (Module.Basis.ofVectorSpaceIndex F K) k L :=
  (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout F K k L)).out.basis
    (Module.Basis.ofVectorSpace F K)

private theorem algebraMapIdentity_516 (i : Module.Basis.ofVectorSpaceIndex F K) :
    basisOfVectorSpaceIndex F K k L i = algebraMap K L (Module.Basis.ofVectorSpace F K i) := by
  simp [basisOfVectorSpaceIndex, IsBaseChange.basis_apply]

section Action

variable {act : (k ≃ₐ[F] k) →* (L ≃ₐ[K] L)}
  (hact : ∀ (s : k ≃ₐ[F] k) (c : k), act s (algebraMap k L c) = algebraMap k L (s c))
include hact

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] in
private theorem actIdentity (s : k ≃ₐ[F] k) (c : k) (x : L) : act s (c • x) = s c • act s x := by
  rw [Algebra.smul_def, map_mul, hact, Algebra.smul_def]

private theorem reprEqFinsupp (s : k ≃ₐ[F] k) (u : L) :
    (basisOfVectorSpaceIndex F K k L).repr (act s u) =
      Finsupp.mapRange s (map_zero s) ((basisOfVectorSpaceIndex F K k L).repr u) := by
  suffices act s u = Finsupp.linearCombination k (basisOfVectorSpaceIndex F K k L) (Finsupp.mapRange s (map_zero s) ((basisOfVectorSpaceIndex F K k L).repr u)) by
    rw [this, Module.Basis.repr_linearCombination]
  conv_lhs => rw [← (basisOfVectorSpaceIndex F K k L).linearCombination_repr u]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum,
    actIdentity hact, algebraMapIdentity_516]

end Action

variable [IsGalois F k] {act : (k ≃ₐ[F] k) →* (L ≃ₐ[K] L)}
  (hact : ∀ (s : k ≃ₐ[F] k) (c : k), act s (algebraMap k L c) = algebraMap k L (s c))
include hact

theorem actIffRange {u : L} : (∀ s, act s u = u) ↔ u ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ s => hx ▸ (act s).commutes x⟩
  rw [← RingHom.coe_range, SetLike.mem_coe, ← (basisOfVectorSpaceIndex F K k L).linearCombination_repr u,
    Finsupp.linearCombination_apply]
  refine sum_mem fun i _ => ?_
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed ((basisOfVectorSpaceIndex F K k L).repr u i)).2
    fun s => by simpa [reprEqFinsupp hact] using congrArg (fun v => (basisOfVectorSpaceIndex F K k L).repr v i) (h s)
  refine ⟨a • Module.Basis.ofVectorSpace F K i, ?_⟩
  simp [algebraMapIdentity_516, ← ha, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

theorem submoduleEqV_4 (V : Submodule k L) (hV : ∀ s, ∀ u ∈ V, act s u ∈ V) :
    Submodule.span k (algebraMap K L '' {h : K | algebraMap K L h ∈ V}) = V := by
  classical
  let σ : (k ≃ₐ[F] k) →* (k ≃+* k) :=
    { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let ρ : (k ≃ₐ[F] k) →* Module.End ℤ L :=
    { toFun g := (act g).toAddMonoidHom.toIntLinearMap
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }
  have key := AlgebraicFunctionFields.V.algebraicIndependentGtIdeal σ ρ (fun g a w => actIdentity hact g a w) (fun a => by
      refine ((minpoly F a).rootSet k).toFinite.subset ?_
      rintro _ ⟨g, rfl⟩
      refine (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
      change Polynomial.aeval ((g : k →ₐ[F] k) a) _ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
    (fun w => ⟨((basisOfVectorSpaceIndex F K k L).repr w).support.image ((basisOfVectorSpaceIndex F K k L).repr w), fun g hg => by
      change act g w = w
      refine (basisOfVectorSpaceIndex F K k L).repr.injective ?_
      rw [reprEqFinsupp hact]
      ext i
      by_cases hi : i ∈ ((basisOfVectorSpaceIndex F K k L).repr w).support
      · exact hg _ (Finset.mem_image_of_mem _ hi)
      · simp [Finsupp.notMem_support_iff.1 hi]⟩) V hV
  conv_rhs => rw [key]
  congr 1
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, fun g => (act g).commutes x⟩
  · rintro ⟨hu, hfix⟩
    obtain ⟨x, rfl⟩ := (actIffRange hact).1 hfix
    exact ⟨x, hu, rfl⟩

end Arithmetic.CurveReduction
