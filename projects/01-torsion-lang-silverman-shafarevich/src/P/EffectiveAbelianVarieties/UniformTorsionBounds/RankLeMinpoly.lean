import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.ModelEmbZetaZetaData
open Matrix ExplicitAbelianVarieties GaloisIsCommMonObjOfIsProperOfTheory

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g)

theorem comapAlgebraMap_2 (N : ℕ+) (m m' : ComplexCarrier g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.complexCarrier 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def rankLeMinpoly (N : ℕ+) : (ComplexCarrier g → ZMod N) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((comapAlgebraMap_2 F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem torsionIdentity_2 (N : ℕ+) (m : ComplexCarrier g → ℤ) : rankLeMinpoly F N (fun i => m i) = F.torsion fun i => m i / N :=
  (comapAlgebraMap_2 F N _ m).2 (funext fun i => by simp)

theorem injectiveInProof_128 (N : ℕ+) : Function.Injective (rankLeMinpoly F N) := fun a b h => by simpa using (comapAlgebraMap_2 F N _ _).1 h

theorem lawIdentity (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) (N : ℕ+) (p : ComplexCarrier g → ZMod N) : s • rankLeMinpoly F N p = rankLeMinpoly F N ((F.law s).map (· N) *ᵥ p) :=
  (F.complexCarrier s N _ _).2 (by simp)

theorem rIdentity_18 (N : ℕ+) (R : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A) (o : (N : ℕ) • R = 0) : ∃ p, rankLeMinpoly F N p = R := by
  have inj : Function.Injective (Pt.map A (i := algebraMap K AlgebraicNumbers) e rfl) := AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A) e rfl
  obtain ⟨z, hz⟩ := F.parameterExp.surj (Pt.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [torsionIdentity_2, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem zModIdentity (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) (i j : ComplexCarrier g) : F.law s i j ∈ subringZMod := by
  simp only [subringZMod, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : ComplexCarrier g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : ComplexCarrier g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.complexCarrier s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.complexCarrier s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end TorsionPoints.P.ModelEmbZetaZetaData

open TorsionPoints.P.ModelEmbZetaZetaData CategoryTheory MonObj Multiplicative in
theorem TorsionPoints.P.vEqZero (_ : TorsionPoints.EvalDetLogCondition) : TorsionPoints.MatrixIsHomogeneousCondition := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((ExplicitAbelianVarieties.algebraMapAlgebraicNumbers K).2 (avImpl A) e).1
  let h : Multiplicative (GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) →* GeometricPoint A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : DualCondition K → Matrix (SiegelModularVarieties.idealMvPowerSeries_2 A.dimension) (SiegelModularVarieties.idealMvPowerSeries_2 A.dimension) subringZMod := fun s => .of fun i j => ⟨F.law (overSpec s) i j, zModIdentity F _ i j⟩
  have relIndexNeZero := Matrix.map_injective (m := SiegelModularVarieties.idealMvPowerSeries_2 A.dimension) (n := SiegelModularVarieties.idealMvPowerSeries_2 A.dimension) (f := subringZMod.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, relIndexNeZero (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    relIndexNeZero ((F.law.map_mul (overSpec s) (overSpec t)).trans (Matrix.map_mul (f := subringZMod.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (rankLeMinpoly F n)), fun n => ⟨hi.comp (injectiveInProof_128 F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.hom (lawIdentity F (overSpec s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.hom (torsionIdentity_2 F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := rIdentity_18 F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.hom q⟩
