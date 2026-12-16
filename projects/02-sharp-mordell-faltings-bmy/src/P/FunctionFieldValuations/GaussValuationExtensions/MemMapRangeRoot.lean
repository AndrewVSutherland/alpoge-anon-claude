import P.FunctionFieldValuations.GaussValuationExtensions.IsHomogeneousEvalCondition

noncomputable section
namespace Arithmetic.FunctionFieldValuations.AevalAevalYSubringTheory
open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def S (R : Subring K) : Subring K[X] := (mapRingHom R.subtype).range

theorem submoduleIffCoeffMembership {R : Subring K} {a : K[X]} : a ∈ S R ↔ ∀ j, a.coeff j ∈ R := by
  simp only [S, mem_map_range, Subring.range_subtype]

def T (R : Subring K) : Subring K[X][Y] := (mapRingHom (S R).subtype).range

theorem coeffIff {R : Subring K} {p : K[X][Y]} : p ∈ T R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  simp only [T, mem_map_range, Subring.range_subtype, submoduleIffCoeffMembership]

theorem arithmeticMem_9 {R : Subring K} {a : K} (ha : a ∈ R) : C (C a) ∈ T R :=
  ⟨C ⟨C a, ⟨C ⟨a, ha⟩, by simp⟩⟩, by simp⟩

theorem arithmeticMem_7 (R : Subring K) : (C X : K[X][Y]) ∈ T R := ⟨C ⟨X, ⟨X, by simp⟩⟩, by simp⟩

theorem arithmeticMem_8 (R : Subring K) : (X : K[X][Y]) ∈ T R := ⟨X, by simp⟩

theorem aevalMemAdjoin {R : Subring K} {φ : L} {s : Set L} (hφ : φ ∈ s) {a : K[X]} (ha : a ∈ S R) :
    aeval φ a ∈ gen R s := by
  rw [a.as_sum_support_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X]
  exact Subring.mul_mem _ (algebraMapMemGen (submoduleIffCoeffMembership.1 ha j)) (Subring.pow_mem _ (genMembership hφ) _)

variable {m : ℕ}

theorem aevalAevalMemGen (c : EtaleCoordinates K L m) {R : Subring K} {p : K[X][Y]} (hp : p ∈ T R) : c.val p ∈ gen R {c.φ, c.z} := by
  simp only [EtaleCoordinates.val]
  rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aevalMemAdjoin (by simp) (submoduleIffCoeffMembership.2 fun j => coeffIff.1 hp i j))
    (Subring.pow_mem _ (genMembership (by simp)) _)

theorem aevalAevalEqA (c : EtaleCoordinates K L m) {R : Subring K} {y : L} (hy : y ∈ gen R {c.φ, c.z}) :
    ∃ p ∈ T R, c.val p = y := by
  have : gen R {c.φ, c.z} ≤ (T R).map (aevalAeval c.φ c.z).toRingHom := by
    refine genBound.2 ⟨fun a ha => ⟨C (C a), arithmeticMem_9 ha, by simp⟩, ?_⟩
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, arithmeticMem_7 R, by simp⟩, ⟨X, arithmeticMem_8 R, by simp⟩⟩
  obtain ⟨p, hp, e⟩ := this hy
  exact ⟨p, hp, e⟩

theorem reduce (c : EtaleCoordinates K L m) {R : Subring K} (monic : c.G.Monic) (root : c.val c.G = 0) (hG : c.G ∈ T R)
    {p : K[X][Y]} (hp : p ∈ T R) : ∃ r ∈ T R, r.degree < c.G.degree ∧ c.val r = c.val p := by
  refine ⟨p %ₘ c.G, ?_, degree_modByMonic_lt p monic, ?_⟩
  · obtain ⟨p₀, e₀⟩ := hp; obtain ⟨G₀, e₁⟩ := hG
    have m₀ : G₀.Monic := monic_of_injective (S R).subtype_injective (by
      have e := e₁; simp only [coe_mapRingHom] at e; rw [e]; exact monic)
    refine ⟨p₀ %ₘ G₀, ?_⟩
    simp only [coe_mapRingHom] at e₀ e₁ ⊢
    rw [map_modByMonic _ m₀, e₀, e₁]
  · have := congrArg (aevalAeval c.φ c.z) (modByMonic_add_div p c.G)
    simp only [EtaleCoordinates.val] at root ⊢
    rw [map_add, map_mul, root, zero_mul, add_zero] at this
    exact this

section field
variable (c : EtaleCoordinates K L m)

abbrev α : K[X] →+* K⟮c.φ⟯ := (aeval (AdjoinSimple.gen K c.φ)).toRingHom

theorem aevalIdentity_787 (a : K[X]) : (α c a : L) = aeval c.φ a := by
  have := aeval_algHom_apply (K⟮c.φ⟯).val (AdjoinSimple.gen K c.φ) a
  simpa using this.symm

theorem injectiveInProof_98 (tr : Transcendental K c.φ) : Function.Injective (α c) := fun a b e => by
  have := congrArg (fun x : K⟮c.φ⟯ => (x : L)) e
  simp only [aevalIdentity_787] at this
  exact transcendental_iff_injective.1 tr this

theorem polynomialIdentity_14 (p : K[X][Y]) : aeval c.z (p.map (α c)) = c.val p := by
  have : ((aeval c.z : K⟮c.φ⟯[X] →ₐ[K⟮c.φ⟯] L).toRingHom.comp (mapRingHom (α c))) =
      (aevalAeval c.φ c.z : K[X][Y] →ₐ[K] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp
    · simp
  exact congrArg (fun f => f p) this

theorem finrankPos_5 (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L) (root : c.val c.G = 0) :
    0 < finrank K⟮c.φ⟯ L := by
  by_contra h0
  have h1 : c.G = 1 := eq_one_of_monic_natDegree_zero monic (by omega)
  rw [h1] at root
  simp [EtaleCoordinates.val] at root

theorem isIntegralEqNatDegree (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) :
    IsIntegral K⟮c.φ⟯ c.z ∧ (minpoly K⟮c.φ⟯ c.z).natDegree = c.G.natDegree := by
  have : FiniteDimensional K⟮c.φ⟯ L := Module.finite_of_finrank_pos (finrankPos_5 c monic degree root)
  have hz : IsIntegral K⟮c.φ⟯ c.z := .of_finite _ _
  have htop : K⟮c.φ⟯⟮c.z⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact top
  refine ⟨hz, ?_⟩
  rw [degree, ← adjoin.finrank hz, htop, finrank_top']

theorem rootsIffNatDegree (tr : Transcendental K c.φ) (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) (p : K[X][Y]) : c.val p = 0 ↔ c.G ∣ p := by
  obtain ⟨hz, hdegImpl⟩ := isIntegralEqNatDegree c monic degree root top
  constructor
  · intro h0
    rw [← modByMonic_eq_zero_iff_dvd monic]
    by_contra hr
    have e : c.val (p %ₘ c.G) = 0 := by
      have := congrArg (aevalAeval c.φ c.z) (modByMonic_add_div p c.G)
      simp only [EtaleCoordinates.val] at root h0 ⊢
      rw [map_add, map_mul, root, zero_mul, add_zero, h0] at this
      exact this
    have hr' : (p %ₘ c.G).map (α c) ≠ 0 := by
      rwa [Ne, Polynomial.map_eq_zero_iff (injectiveInProof_98 c tr)]
    have h1 := minpoly.degree_le_of_ne_zero K⟮c.φ⟯ c.z hr' (by rw [polynomialIdentity_14]; exact e)
    rw [degree_map_eq_of_injective (injectiveInProof_98 c tr)] at h1
    have h2 := degree_modByMonic_lt p monic
    rw [degree_eq_natDegree (minpoly.ne_zero hz), hdegImpl, ← degree_eq_natDegree monic.ne_zero] at h1
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · rintro ⟨q, rfl⟩
    simp only [EtaleCoordinates.val] at root ⊢
    rw [map_mul, root, zero_mul]

theorem derivativeNeZero_5 [CharZero K] (tr : Transcendental K c.φ) (monic : c.G.Monic)
    (degree : c.G.natDegree = finrank K⟮c.φ⟯ L) (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) :
    c.val (derivative c.G) ≠ 0 := by
  intro h
  have hd := (rootsIffNatDegree c tr monic degree root top _).1 h
  have n0 : c.G.natDegree ≠ 0 := by rw [degree]; exact (finrankPos_5 c monic degree root).ne'
  have hNeInProof : derivative c.G ≠ 0 := fun h' => n0 (derivative_eq_zero.1 h')
  have h1 := Polynomial.natDegree_le_of_dvd hd hNeInProof
  have h2 := natDegree_derivative_lt n0
  omega

end field
end Arithmetic.FunctionFieldValuations.AevalAevalYSubringTheory
