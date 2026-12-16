module
public import P.ResidueGeometry.FiltrationSystems.ChainClear
import P.ResidueGeometry.FiltrationSystems.SubMemKerIffAddSubgroup
import P.ResidueGeometry.FiltrationSystems.IsHomogeneousIffClosure

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev isHomogeneousIdentity (a : VectorModPow p m) : MixedSampleSpace → ZMod (p ^ (m + 1)) := linearForm _ ι a
def submoduleZMod_58 (N : subringInProof_5 p m) : MixedSampleSpace → N → ZMod (p ^ (m + 1)) := fun ω a => isHomogeneousIdentity ι a.1 ω

private def polynomialMvPolynomial_30 (ω : MixedSampleSpace) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := isHomogeneousIdentity ι a ω
  map_add' a b := congrFun (formEqSym ι a b) ω
  map_smul' c a := congrFun (mulEqMvPolynomial ι c a) ω

private def submoduleSubfieldZMod_3 {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) :
    VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def zMod_129 (N : subringInProof_5 p m) (d : ℕ) :
    (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => submoduleSubfieldZMod_3 x a.1) fun x y => funext fun a => by
    simp [submoduleSubfieldZMod_3, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : subringInProof_5 p m} {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ}

private theorem powBoundInProof_21 : 2 ≤ p ^ (m + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem submoduleZModIffEqLocus {ω ω' : MixedSampleSpace} :
    submoduleZMod_58 ι N ω = submoduleZMod_58 ι N ω' ↔ N ≤ (polynomialMvPolynomial_30 ι ω).eqLocus (polynomialMvPolynomial_30 ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩,
    fun h => funext fun a => LinearMap.mem_eqLocus.1 (h a.2)⟩

private theorem submoduleSubfieldIdentity_11 (ψ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : VectorModPow p m}
    (ha : a ∈ low p m d) : submoduleSubfieldZMod_3 (fun l : Fin d => ψ (basisVec l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [submoduleSubfieldZMod_3, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [basisVec]
    · intro l _ hl
      simp [show i ≠ l from fun e => hl (Fin.ext e.symm)]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem zModIff_11 {x : Fin d → ZMod (p ^ (m + 1))} :
    x ∈ (zMod_129 N d).ker ↔ ∀ a ∈ N, submoduleSubfieldZMod_3 x a = 0 := by
  simp [AddMonoidHom.mem_ker, zMod_129, funext_iff]

private theorem submoduleZModEqZMod_5 (h : N ≤ low p m d) :
    submoduleZMod_58 ι N = zMod_129 N d ∘ fun ω (l : Fin d) => coordVar (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  refine (submoduleSubfieldIdentity_11 (polynomialMvPolynomial_30 ι ω) (h a.2)).symm.trans ?_
  exact congrArg (fun x => submoduleSubfieldZMod_3 x a.1) (funext fun l => congrFun (finsuppEqCoord ι l) ω)

private theorem zModIdentity_160 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (zMod_129 (N ⊓ N') d).ker = (zMod_129 N d).ker ⊔ (zMod_129 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => zModIff_11.2 fun a ha =>
    zModIff_11.1 hx a ha.1) fun x hx => zModIff_11.2 fun a ha => zModIff_11.1 hx a ha.2)
  obtain ⟨ψ, hN, hN'⟩ := ExtensionPropertyBaerTheory.isHomogeneousIffClosure (submoduleSubfieldZMod_3 x) (zModIff_11.1 hx)
  have hy : _ ∈ (zMod_129 N' d).ker :=
    zModIff_11.2 fun a ha => (submoduleSubfieldIdentity_11 ψ (h' ha)).trans (hN' a ha)
  have hxy : x - (fun l : Fin d => ψ (basisVec l)) ∈ (zMod_129 N d).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    funext a
    exact (hN a a.2).symm.trans (submoduleSubfieldIdentity_11 ψ (h a.2)).symm
  simpa using AddSubgroup.add_mem_sup hxy hy

private theorem zModIffPolynomialIdentity {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      lowDigits p i x = lowDigits p i y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, lowDigits, lowDigits, ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_eq_natCast_iff]
  have h := Nat.ModEq.mul_left_cancel_iff' (a := x.val) (b := y.val) (m := p ^ i)
    (pow_ne_zero (m + 1 - i) (Fact.out : p.Prime).ne_zero)
  rwa [← pow_add, Nat.sub_add_cancel hi] at h

private theorem submoduleZModIffPolynomialIdentity (hj : ∀ l, j l ≤ m + 1) {ω ω' : MixedSampleSpace} :
    submoduleZMod_58 ι (wittVector_3 g j) ω = submoduleZMod_58 ι (wittVector_3 g j) ω' ↔
      ∀ l, lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω) =
        lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω') := by
  rw [submoduleZModIffEqLocus, wittVector_3, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [isHomogeneousMemAlgebraMap, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, map_smul, map_smul]
  exact zModIffPolynomialIdentity (hj l) _ _

theorem locIdentity_17 (g : stableGLModPow p m) (a : VectorModPow p m) : moveVar (stableGLToRenaming _ ι g) (isHomogeneousIdentity ι a) = isHomogeneousIdentity ι (g.1 a) :=
  matrixZModIdentity_2 ι powBoundInProof_21 g a

theorem matrixZModZModGt (g : stableGLModPow p m) (d : ℕ) :
    IsUniformLocal fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column g l) ω := by
  convert (coordGt (q := p ^ (m + 1)) powBoundInProof_21 (Fin.valEmbedding.trans ι : Fin d ↪ ℕ)).locInProof
    (stableGLToRenaming _ ι g) using 1
  funext ω l
  rw [isHomogeneousIdentity, ResidueGeometry.column, ← matrixZModIdentity_2 ι powBoundInProof_21]
  exact congrFun (finsuppEqCoord ι l) _

theorem lowDependsOn {a : VectorModPow p m} (h : SubgroupZModFinrankIdentityCondition a) : IsUniformLocal (isHomogeneousIdentity ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (iffCardSubmoduleIndep.1 (matrixZModZModGt g 1)).1 0

theorem dependsOnSubmoduleZMod (h : N ≤ low p m d) :
    DependsOn (submoduleZMod_58 ι N) (coordIndices (p ^ (m + 1)) ι d : Set MixedAlphabetIndex) := by
  intro ω ω' agree
  rw [submoduleZModEqZMod_5 h]
  refine congrArg (zMod_129 N d) (funext fun l => ?_)
  simp only [coordVar, agree _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))]

theorem submoduleZMod_76 (h : N ≤ N') : IsDeterminedBy (submoduleZMod_58 ι N) (submoduleZMod_58 ι N') :=
  fun _ _ e => submoduleZModIffEqLocus.2 (h.trans (submoduleZModIffEqLocus.1 e))

theorem submoduleZModGtPolynomialIdentity (hj : ∀ l, j l ≤ m + 1) :
    IsDeterminedBy (submoduleZMod_58 ι (wittVector_3 g j)) (fun ω (l : Fin d) => lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω)) ∧
    IsDeterminedBy (fun ω (l : Fin d) => lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω)) (submoduleZMod_58 ι (wittVector_3 g j)) :=
  ⟨fun _ _ e => (submoduleZModIffPolynomialIdentity hj).2 (congrFun e),
    fun _ _ e => funext ((submoduleZModIffPolynomialIdentity hj).1 e)⟩

private theorem linearIndependentEqIsIntegral (h : N.FG) : ∃ d, N ≤ low p m d := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.sup (·.support.sup id) + 1, Submodule.span_le.2 fun a ha l hl => ?_⟩
  exact Nat.lt_add_one_of_le
    ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := (·.support.sup id)) ha))

theorem submoduleZMod_82 (h : N.FG) (h' : N'.FG) :
    ConditionallyIndependent (submoduleZMod_58 ι N) (submoduleZMod_58 ι N') (submoduleZMod_58 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := linearIndependentEqIsIntegral (h.sup h')
  obtain ⟨hN, hN'⟩ := sup_le_iff.1 hd
  rw [submoduleZModEqZMod_5 hN, submoduleZModEqZMod_5 hN', submoduleZModEqZMod_5 (inf_le_left.trans hN)]
  exact ExtensionPropertyBaerTheory.subMemKerIffAddSubgroup (coordGt powBoundInProof_21 (Fin.valEmbedding.trans ι)) _ _ _
    (zModIdentity_160 hN hN')

end ArithmeticProofFramework.PrimePowerModules
