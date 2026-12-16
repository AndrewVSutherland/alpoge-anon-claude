module

public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
import P.ResidueGeometry.GroupActionModules.MapSupLapply

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

private def zModSubmoduleSubfield_2 (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem polynomialIdentity_83 (l : ℕ) : zModSubmoduleSubfield_2 p m (Polynomial.X ^ l) = basisVec l := by
  simpa [zModSubmoduleSubfield_2, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem polynomialEqAdd (f : (ZMod (p ^ (m + 1)))[X]) :
    zModSubmoduleSubfield_2 p m (Polynomial.X * f) = supportEqAlgebraMap p m (· + 1) (zModSubmoduleSubfield_2 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, polynomialIdentity_83, polynomialIdentity_83, map_smul, finsuppMapDomainSingleEq]

private def colLeSpan (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem polynomialMembership_4 : Polynomial.X - 1 ∈ colLeSpan p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem zModMembership : (p : (ZMod (p ^ (m + 1)))[X]) ∈ colLeSpan p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem polynomialMemPow_2 : Polynomial.X ^ p ^ m - 1 ∈ colLeSpan p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 polynomialMembership_4).pow_pow_add_one zModMembership m)

omit [Fact p.Prime] in
private theorem evalEqZero_81 {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ colLeSpan p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (colLeSpan p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [colLeSpan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem castMemPow (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ colLeSpan p m ^ n) :
    ∃ G : subringInProof_5 p m, X.submoduleInProof_72 Nat.cast G ∧ zModSubmoduleSubfield_2 p m f ∈ G ∧
      ∀ v ∈ G, (zModSubmoduleSubfield_2 p m).symm v ∈ colLeSpan p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨subringInProof_85 p m (zModSubmoduleSubfield_2 p m f).support, SubfieldActSubgroupZModModulesData.submoduleInProof_72.submoduleInProof_241 _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (colLeSpan p m) n] at hf
    nth_rw 1 [colLeSpan] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, hPowEqAeval, hEqInProof_36⟩ := ih hy
    obtain ⟨G', hG', hzG, hHpres_5⟩ := ih hz
    have liftInProof_38 : ∀ u ∈ G ⊔ G', (zModSubmoduleSubfield_2 p m).symm u ∈ colLeSpan p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (hEqInProof_36 g hg) (hHpres_5 g' hg')
    have e₁ : ∀ s, zModSubmoduleSubfield_2 p m ((Polynomial.X - 1) * s) =
        (supportEqAlgebraMap p m (· + 1) - LinearMap.id : VectorModPow p m →ₗ[_] _) (zModSubmoduleSubfield_2 p m s) := by
      simp [sub_mul, polynomialEqAdd]
    have e₂ : ∀ s, zModSubmoduleSubfield_2 p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] _)
          (zModSubmoduleSubfield_2 p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.submoduleEqTop hG').polynomialIdentity_2, ?_, fun v hvImpl => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left hPowEqAeval))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right hzG))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hvImpl
      rw [pow_succ' (colLeSpan p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (zModSubmoduleSubfield_2 p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul polynomialMembership_4 (liftInProof_38 u hu)
      · rw [← (zModSubmoduleSubfield_2 p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul zModMembership (liftInProof_38 u' hu')

private theorem castAevalIdentity : X.submoduleInProof_72 Nat.cast (aevalIdentity_2 (basisVec (p ^ m) - basisVec 0)) := by
  obtain ⟨G, hG, hf, hvImpl⟩ := castMemPow X (m + 1) polynomialMemPow_2
  have subIsSymm : ∀ l, (zModSubmoduleSubfield_2 p m).symm (basisVec l) = Polynomial.X ^ l := fun l =>
    (zModSubmoduleSubfield_2 p m).symm_apply_eq.2 (polynomialIdentity_83 l).symm
  convert hG.aevalEqRange {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨hFInProof_4, hvSImpl⟩ => ?_
  · rwa [map_sub, polynomialIdentity_83, ← pow_zero Polynomial.X, polynomialIdentity_83] at hf
  · exact sub_mem (submoduleSubfieldMemSubring (by simp)) (submoduleSubfieldMemSubring (by simp))
  rw [SetLike.mem_coe, subringInProof_85, Finsupp.supported_eq_span_single, Set.image_pair] at hvSImpl
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hvSImpl
  have h0 := evalEqZero_81 (hvImpl _ hFInProof_4)
  simp only [map_add, map_smul, subIsSymm, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem SubfieldActSubgroupZModModulesData.subringConditionFinsupp {a : ℕ} {v : VectorModPow p m} (h : v a = 1) : X.SubringCondition_6 (Finsupp.single a 1) (aevalIdentity_2 v) := by
  refine SubfieldActSubgroupZModModulesData.SubringCondition_6.squareAlt m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
    (Finsupp.lapply (p ^ m)).smulRight (basisVec a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : SubalgebraEndIdemSupportIdentityData f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => valueEqZero_135.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (aevalIdentity_2 (basisVec (p ^ m) - basisVec 0)).map f = aevalIdentity_2 v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((castAevalIdentity X).map hf).subringCondition

end ArithmeticProofFramework.PrimePowerModules
