import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace algEquivOfInjectiveField

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem rankIdentity_7 {N M P : Submodule k K} (hNM : N ≤ M) (hMLeP : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion hMLeP
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have hkerImpl : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion hMLeP x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion hMLeP x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ hkerImpl.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem rankLeAdjoin {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem rankIdentity_3 (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem rankIdentity_15 (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem rankIdentity_10 {hLNonneg L : Submodule k K} (h : hLNonneg ≤ L) :
    Module.rank k L = Module.rank k (Quot L hLNonneg) + Module.rank k hLNonneg := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end algEquivOfInjectiveField

namespace algEquivOfInjectiveField

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem linearMapIffMul {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem xMemAlgebraicIndependent {t x : K} : x ∈ existsCharZeroIsAlgClosed_2 k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold existsCharZeroIsAlgClosed_2
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem qMemIdealDep (t : K) : t ∈ existsCharZeroIsAlgClosed_2 k t :=
  xMemAlgebraicIndependent.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem factorialIdentity {t : K} (ht0Impl : t ≠ 0) (m : ℕ) : submoduleInProof_58 k t m =
    (existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊓ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [submoduleInProof_58, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨xMemAlgebraicIndependent.mpr h1, (linearMapIffMul (pow_ne_zero _ ht0Impl)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact xMemAlgebraicIndependent.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨xMemAlgebraicIndependent.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact xMemAlgebraicIndependent.mp ((linearMapIffMul (pow_ne_zero _ ht0Impl)).mp h2)

section
variable {t : K} (ht0Impl : t ≠ 0)
include ht0Impl

theorem mulMemToSubmodule_4 {m : ℕ} {b x : K} (hb : b ∈ existsCharZeroIsAlgClosed_2 k t⁻¹)
    (hx : x ∈ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [linearMapIffMul (pow_ne_zero _ ht0Impl)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem toSubmoduleBound_2 {m m' : ℕ} (h : m ≤ m') :
    (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [linearMapIffMul (pow_ne_zero _ ht0Impl)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (qMemIdealDep _) hx)
  exact monotone_nat_of_le_succ hs h

theorem toSubmoduleBound_4 (m : ℕ) : (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule ≤
    (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [linearMapIffMul (pow_ne_zero _ ht0Impl), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (qMemIdealDep _) _) hx)

omit ht0Impl in
theorem toSubmoduleBound (m : ℕ) : (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (qMemIdealDep t)) _) (Algebra.mem_sup_right hb))

theorem rankEqCardinal_2 (n : ℕ) (hn : Module.rank k (Quot (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule
      ((existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [rankLeAdjoin]
    · simp
    · intro x hx
      rw [linearMapIffMul (pow_ne_zero _ ht0Impl)] at hx
      simpa using hx
  | succ m ih =>
    rw [rankIdentity_7 (toSubmoduleBound_4 ht0Impl m) (toSubmoduleBound_2 ht0Impl (Nat.le_succ m)), ih]
    have hmapImpl : Module.rank k (Quot ((existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine rankIdentity_3 (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ ht0Impl) hab
      · ext x
        rw [linearMapIffMul (pow_ne_zero _ ht0Impl), linearMapIffMul (inv_ne_zero ht0Impl),
          linearMapIffMul (pow_ne_zero _ ht0Impl)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ ht0Impl, one_mul]
        rw [this]
    rw [hmapImpl]
    push_cast
    ring

end

end algEquivOfInjectiveField

namespace algEquivOfInjectiveField

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem toSubmoduleIdentity_11 {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((existsCharZeroIsAlgClosed_2 k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((existsCharZeroIsAlgClosed_2 k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊓ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have hallImpl : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp hallImpl)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (existsCharZeroIsAlgClosed_2 k t), one_mem (existsCharZeroIsAlgClosed_2 k t⁻¹)⟩

theorem toSubmoduleBound_3 {t : K} (ht0Impl : t ≠ 0)
    [Module.Finite k (Quot (existsCharZeroIsAlgClosed_2 k t).toSubmodule
      ((existsCharZeroIsAlgClosed_2 k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ existsCharZeroIsAlgClosed_2 k t)
    (h3Impl : ∀ f, f ∈ existsCharZeroIsAlgClosed_2 k t⁻¹ ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ existsCharZeroIsAlgClosed_2 k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule ≤
      (existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊔
        (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (existsCharZeroIsAlgClosed_2 k t).toSubmodule
      ((existsCharZeroIsAlgClosed_2 k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (h3Impl (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (linearMapIffMul (pow_ne_zero _ ht0Impl)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => toSubmoduleBound_2 ht0Impl ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ existsCharZeroIsAlgClosed_2 k t, t⁻¹ ^ j * x ∈ (existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊔
      (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((existsCharZeroIsAlgClosed_2 k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (existsCharZeroIsAlgClosed_2 k t).toSubmodule)
          (⟨x, hx⟩ : (existsCharZeroIsAlgClosed_2 k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (existsCharZeroIsAlgClosed_2 k t).toSubmodule) - ∑ i, c i • y i ∈
          ((existsCharZeroIsAlgClosed_2 k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (existsCharZeroIsAlgClosed_2 k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, hJInvIdentity_3⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := hJInvIdentity_3
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (mulMemToSubmodule_4 ht0Impl (pow_mem (qMemIdealDep _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ ht0Impl, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht0Impl), one_mul]
  rw [this]
  exact key n _ hn

end algEquivOfInjectiveField

namespace algEquivOfInjectiveField

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem countImpl {t : K} (ht0Impl : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule
      ((existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (hL0Impl : Module.rank k ↥((existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊓ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule ≤
      (existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊔ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) ∧
      finrank k (submoduleInProof_58 k t m) + finrank k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) = m * n + 1 := by
  have h5 := rankEqCardinal_2 ht0Impl n hn m
  have hSubmoduleOf := toSubmoduleBound_4 ht0Impl (k := k) m
  have hPle := toSubmoduleBound (k := k) (t := t) m
  rw [factorialIdentity ht0Impl m]
  unfold H
  set constantZeroImpl := (existsCharZeroIsAlgClosed_2 k t).toSubmodule with hB0
  set B1Impl := (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule with hB1
  set P := B1Impl.map (LinearMap.mulLeft k (t ^ m)) with hP
  have hB0' : constantZeroImpl ≤ (existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule := fun x hx => Algebra.mem_sup_left hx
  have hB1' : B1Impl ≤ (existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (constantZeroImpl ⊔ B1Impl) = (existsCharZeroIsAlgClosed_2 k t ⊔ existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule :=
    le_antisymm (sup_le hPle (sup_le hB0' hB1'))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have hmodImpl : P ⊓ constantZeroImpl ⊔ B1Impl = P ⊓ (constantZeroImpl ⊔ B1Impl) := inf_sup_assoc_of_le constantZeroImpl hSubmoduleOf
  have h1 := rankIdentity_7 (le_sup_right : B1Impl ≤ P ⊓ constantZeroImpl ⊔ B1Impl) (sup_le inf_le_left hSubmoduleOf)
  have h2 := rankIdentity_15 P (constantZeroImpl ⊔ B1Impl)
  rw [hsup] at h2
  have h3 := (rankIdentity_15 (P ⊓ constantZeroImpl) B1Impl).symm
  have hinf : P ⊓ constantZeroImpl ⊓ B1Impl = constantZeroImpl ⊓ B1Impl := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans hSubmoduleOf)
  rw [hinf] at h3
  have h4 := rankIdentity_10 (le_inf (inf_le_right.trans hSubmoduleOf) inf_le_left : constantZeroImpl ⊓ B1Impl ≤ P ⊓ constantZeroImpl)
  rw [hmodImpl] at h1
  rw [hmodImpl] at h3
  rw [h5, h2, h3] at h1
  rw [hL0Impl] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have hRankLtAleph0IffIdentity := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have frInProof_2 : FiniteDimensional k ↥(P ⊓ constantZeroImpl) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨hRankLtAleph0IffIdentity, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end algEquivOfInjectiveField

theorem algEquivOfInjectiveField : ArithmeticConditionCondition_13 := by
  intro _ iSupConstZero aevalSubalgebraCoe_3 hPl k K _ _ _ _ valuationAlgebraMap_6 logHeightInProof_9 t ht
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := iSupConstZero k K valuationAlgebraMap_6
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := aevalSubalgebraCoe_3 k K valuationAlgebraMap_6 t ht
  obtain ⟨-, h2', h3Impl, -, h5'⟩ := aevalSubalgebraCoe_3 k K valuationAlgebraMap_6 t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K valuationAlgebraMap_6
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at h5'
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (h5' ▸ hnpos)
  have hn : Module.rank k (Quot (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule
      ((existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, h5']
  have hL0Impl : Module.rank k ↥((existsCharZeroIsAlgClosed_2 k t).toSubmodule ⊓ (existsCharZeroIsAlgClosed_2 k t⁻¹).toSubmodule) = 1 := by
    rw [algEquivOfInjectiveField.toSubmoduleIdentity_11 h2 h2' hP2 logHeightInProof_9.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := algEquivOfInjectiveField.toSubmoduleBound_3 ht0Impl h3 h3Impl
  refine ⟨(algEquivOfInjectiveField.countImpl ht0Impl _ hn hL0Impl m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (algEquivOfInjectiveField.countImpl ht0Impl _ hn hL0Impl m (hm0 m hm)).2⟩

end Arithmetic.SmoothCurve
