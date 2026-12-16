import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections

open GradedRingModels (subgroupInProof AlgebraicNumbersImpl MvPolynomialIsHomogeneousCondition)

section aInProof_9
variable {T : subgroupInProof}

theorem matrixIffPow_3 {j : ℕ} {f : T.R} : T.matrixInProof_16 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem matrixInProof_792 (j : ℕ) : T.matrixInProof_16 j 0 := matrixIffPow_3.2 fun s x => by simp

theorem matrixInProof_731 : T.matrixInProof_16 0 1 := matrixIffPow_3.2 fun s x => by simp

theorem matrixAlgebraMap_10 (q : AlgebraicNumbersImpl) : T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R q) := matrixIffPow_3.2 fun s x => by simp

theorem matrixInProof_769 {i j : ℕ} {f g : T.R} (hf : T.matrixInProof_16 i f) (hg : T.matrixInProof_16 j g) : T.matrixInProof_16 (i + j) (f * g) :=
  matrixIffPow_3.2 fun s x => by rw [map_mul, map_mul, matrixIffPow_3.1 hf s x, matrixIffPow_3.1 hg s x, pow_add]; ring

theorem matrixInProof_908 {j : ℕ} {f g : T.R} (hf : T.matrixInProof_16 j f) (hg : T.matrixInProof_16 j g) : T.matrixInProof_16 j (f + g) :=
  matrixIffPow_3.2 fun s x => by rw [map_add, map_add, matrixIffPow_3.1 hf s x, matrixIffPow_3.1 hg s x]; ring

theorem matrixInProof_921 {j : ℕ} {f : T.R} (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (-f) :=
  matrixIffPow_3.2 fun s x => by rw [map_neg, map_neg, matrixIffPow_3.1 hf s x]; ring

theorem matrixInProof_895 {j : ℕ} {f : T.R} (hf : T.matrixInProof_16 j f) (n : ℕ) : T.matrixInProof_16 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (matrixInProof_731 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact matrixInProof_769 ih hf

theorem fEqZero_32 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgebraicNumbersImpl id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgebraicNumbersImpl).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem aIdentity_149 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem fIdentity_57 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.matrixInProof_16 j f) (hg : ∀ i, T.matrixInProof_16 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply aIdentity_149 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := matrixIffPow_3.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [matrixIffPow_3.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => fEqZero_32 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply fEqZero_32; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply fEqZero_32; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem matrixInProof_912 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.matrixInProof_16 j g) (hagImpl : T.matrixInProof_16 (l + j) (a * g)) : T.matrixInProof_16 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.grImpl a
  have hzeroImpl : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi hilImpl
    have hm : c i * g = 0 := by
      apply fEqZero_32; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (aIdentity_149 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg hilImpl, zero_mul]
        · intro s hs
          have e1 := matrixIffPow_3.1 hagImpl (Units.mk0 s hs) x
          have e2 := matrixIffPow_3.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have e3Impl : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [matrixIffPow_3.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := e3Impl
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi hilImpl => hzeroImpl i hi hilImpl)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => hzeroImpl i hi (fun h => hl (h ▸ hi)))]
    exact matrixInProof_792 l

theorem mulMembership_52 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aevalEqU A) (hg : g ∈ T.aevalEqU A) : f * g ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem addMembership_57 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aevalEqU A) (hg : g ∈ T.aevalEqU A) : f + g ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem mapNegSubgroupMem {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aevalEqU A) : -f ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem mapOneSubgroupMem_3 {A : Subgroup T.G} : (1 : T.R) ∈ T.aevalEqU A := fun γ _ => map_one _
theorem mapZeroSubgroupMem {A : Subgroup T.G} : (0 : T.R) ∈ T.aevalEqU A := fun γ _ => map_zero _
theorem powMembership_62 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aevalEqU A) (n : ℕ) : f ^ n ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem fMemBot_5 (f : T.R) : f ∈ T.aevalEqU ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem cIdentity_41 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem valInProof_32 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hdfImpl_2, hMaxEqBy_3, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, addMembership_57 (mulMembership_52 hf hg') (mulMembership_52 hf' hg), g * g', mulMembership_52 hg hg',
    matrixInProof_908 (matrixInProof_769 hdfImpl hMaxEqBy_3) (by rw [add_comm]; exact matrixInProof_769 hdfImpl_2 torsionPoints), matrixInProof_769 torsionPoints hMaxEqBy_3,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem valInProof_21 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hdfImpl_2, hMaxEqBy_3, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', mulMembership_52 hf hf', g * g', mulMembership_52 hg hg', matrixInProof_769 hdfImpl hdfImpl_2, matrixInProof_769 torsionPoints hMaxEqBy_3,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem valInProof_24 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  refine ⟨j, -f, mapNegSubgroupMem hf, g, hg, matrixInProof_921 hdfImpl, torsionPoints, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem valInProof_28 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, mapZeroSubgroupMem, 1, mapOneSubgroupMem_3, matrixInProof_792 0, matrixInProof_731, by simp, by simp, by simp⟩

theorem valInProof_23 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, mapOneSubgroupMem_3, 1, mapOneSubgroupMem_3, matrixInProof_731, matrixInProof_731, by simp, by simp, by simp⟩

theorem valInProof_31 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have rEqZero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply rEqZero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, torsionPoints, hdfImpl, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end aInProof_9

def subringInProof_413 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valInProof_21 h h'⟩
  one_mem' := ⟨1, valInProof_23⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valInProof_32 h h'⟩
  zero_mem' := ⟨0, valInProof_28⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, valInProof_24 h⟩

theorem subringIffVal_3 {T : subgroupInProof} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ subringInProof_413 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def subringInProof_451 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : subringInProof_413 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := cIdentity_41 (Classical.choose_spec (subringInProof_413 T A x).one_mem) valInProof_23
  map_mul' a b := cIdentity_41 (Classical.choose_spec (a * b).2) (valInProof_21 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := cIdentity_41 (Classical.choose_spec (subringInProof_413 T A x).zero_mem) valInProof_28
  map_add' a b := cIdentity_41 (Classical.choose_spec (a + b).2) (valInProof_32 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem valSubring_2 {T : subgroupInProof} {A : Subgroup T.G} {x : T.X} (a : subringInProof_413 T A x) : Val A x a.1 (subringInProof_451 T A x a) :=
  Classical.choose_spec a.2

theorem lMembership_8 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨subringInProof_413 T A x, subringInProof_451 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, cIdentity_41 (valSubring_2 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact valSubring_2 ⟨a, ha⟩
  · intro a ha; exact ⟨_, valInProof_31 (valSubring_2 a) ha⟩

def ringHomMemRange_3 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem ringHomMemRangeEq_3 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomMemRange_3 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def toFunMapOne_16 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := ringHomMemRange_3 T Ψ h
  map_one' := T.φ.injective (by rw [ringHomMemRangeEq_3, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [ringHomMemRangeEq_3, map_mul, map_mul, ringHomMemRangeEq_3, ringHomMemRangeEq_3])
  map_zero' := T.φ.injective (by rw [ringHomMemRangeEq_3, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [ringHomMemRangeEq_3, map_add, map_add, ringHomMemRangeEq_3, ringHomMemRangeEq_3])

theorem subringEq_4 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (toFunMapOne_16 T Ψ h s) = Ψ s := ringHomMemRangeEq_3 T Ψ h s

section aInProof_24
variable {T : subgroupInProof}

def toRingEquivInProof_3 (T : subgroupInProof) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem isFractionRingRingEquivOfRingEquivEq_2 (g : T.G) (r : T.R) : toRingEquivInProof_3 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rIdentity_19 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem yIdentity_92 (g : T.G) (y : T.Ω) : toRingEquivInProof_3 T g (toRingEquivInProof_3 T g⁻¹ y) = y := by
  have : ((toRingEquivInProof_3 T g).toRingHom.comp (toRingEquivInProof_3 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [isFractionRingRingEquivOfRingEquivEq_2, isFractionRingRingEquivOfRingEquivEq_2, rIdentity_19]
  exact congrArg (fun ψ => ψ y) this

theorem smulInvSmulEq_3 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.algebraicNumbersIdentity g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem matrixInProof_795 {j : ℕ} {f : T.R} (g : T.G) (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (T.ρ g f) :=
  matrixIffPow_3.2 fun s x => by rw [smulInvSmulEq_3, smulInvSmulEq_3, T.mvPolynomialNeAeval, matrixIffPow_3.1 hf]

theorem rangeMembership_51 (g : T.G) (a : T.F) : toRingEquivInProof_3 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.rangeIff (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.rangeIff _).2 ⟨j, T.ρ g f, T.ρ g h, matrixInProof_795 g hf, matrixInProof_795 g hh, ?_⟩
  rw [ha, map_div₀, isFractionRingRingEquivOfRingEquivEq_2, isFractionRingRingEquivOfRingEquivEq_2]

def toRingHomRangeMembership_3 (T : subgroupInProof) (g : T.G) : T.F →+* T.F :=
  toFunMapOne_16 T ((toRingEquivInProof_3 T g).toRingHom.comp T.φ) (fun a => rangeMembership_51 g a)

theorem subringEqEq_3 (g : T.G) (a : T.F) : T.φ (toRingHomRangeMembership_3 T g a) = toRingEquivInProof_3 T g (T.φ a) :=
  subringEq_4 T _ _ a

theorem valIff_3 (T : subgroupInProof) : ∀ g : T.G, ∃ π, PbImpl g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨toRingHomRangeMembership_3 T g⁻¹, fun a => subringEqEq_3 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, hdfImpl, hDenLeH, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, fMemBot_5 _, T.ρ g h, fMemBot_5 _, matrixInProof_795 g hdfImpl, matrixInProof_795 g hDenLeH,
      by rwa [T.algebraicNumbersIdentity], ?_, by rw [T.algebraicNumbersIdentity, T.algebraicNumbersIdentity]; exact hc⟩
    rw [subringEqEq_3] at ha
    have := congrArg (toRingEquivInProof_3 T g) ha
    rwa [map_mul, yIdentity_92, isFractionRingRingEquivOfRingEquivEq_2, isFractionRingRingEquivOfRingEquivEq_2] at this
  · rintro ⟨j, f, -, h, -, hdfImpl, hDenLeH, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, fMemBot_5 _, T.ρ g⁻¹ h, fMemBot_5 _, matrixInProof_795 g⁻¹ hdfImpl, matrixInProof_795 g⁻¹ hDenLeH,
      by rwa [smulInvSmulEq_3, inv_inv], ?_, by rw [smulInvSmulEq_3, smulInvSmulEq_3, inv_inv]; exact hc⟩
    rw [subringEqEq_3, ← isFractionRingRingEquivOfRingEquivEq_2, ← isFractionRingRingEquivOfRingEquivEq_2, ← map_mul, ha]

theorem valueNeZero_537 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem rangeMembership_44 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.rangeIff _).2 ⟨1, m.z l, m.z i0, m.z1Impl l, m.z1Impl i0, rfl⟩

def ringHomMemRange_5 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (rangeMembership_44 m i0 l))

theorem ringHomMemRangeEq_4 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.φ (ringHomMemRange_5 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (rangeMembership_44 m i0 l))

theorem sumIdentity_455 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem reprIdentity_41 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sumIdentity_455]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sumIdentity_591 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, reprIdentity_41 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [reprIdentity_41 D (t j), reprIdentity_41 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (reprIdentity_41 D a).symm

theorem existsSubalgebra_9 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) : ∃ c : subalgebraInProof_5 m T.n, c.subalgebraInProof x := by
  obtain ⟨I, hI, -⟩ := m.imm x
  let t : Fin T.n → T.F := fun b => ringHomMemRange_5 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => ringHomMemRangeEq_4 m (I 0) (I b.succ))
    rw [subgroupInProof.integralIdentity, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨ringHomMemRangeEq_4 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sumIdentity_455]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem valueEqZero_1449 {K : Type} [Field K] (ψ : AlgebraicNumbersImpl →+* K) (D : Derivation ℤ K K) (q : AlgebraicNumbersImpl) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have hDr : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, hDr, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem fullSubsetAdjoinEq (m : T.AlgebraicNumbersMatrixIntermediate) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem injectiveMapDivEq_5 (m : T.AlgebraicNumbersMatrixIntermediate) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : toRingHomRangeMembership_3 T γ (ringHomMemRange_5 m i0 l) = ringHomMemRange_5 m i0 l :=
  T.φ.injective (by rw [subringEqEq_3, ringHomMemRangeEq_4, map_div₀, isFractionRingRingEquivOfRingEquivEq_2, isFractionRingRingEquivOfRingEquivEq_2, fullSubsetAdjoinEq m hγ, fullSubsetAdjoinEq m hγ])

theorem aIdentity_171 (γ : T.G) (a : T.F) : toRingHomRangeMembership_3 T γ (toRingHomRangeMembership_3 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [subringEqEq_3, subringEqEq_3, yIdentity_92])

theorem injectiveMapDivEq_3 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : toRingHomRangeMembership_3 T γ⁻¹ a = a) : toRingHomRangeMembership_3 T γ (d i a) = d i a := by
  have hInjectiveIdentity_17 : ∀ b, toRingHomRangeMembership_3 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [subringEqEq_3, ht, map_div₀, isFractionRingRingEquivOfRingEquivEq_2, isFractionRingRingEquivOfRingEquivEq_2, fullSubsetAdjoinEq m (inv_mem hγ), fullSubsetAdjoinEq m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => toRingHomRangeMembership_3 T γ (d i (toRingHomRangeMembership_3 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show toRingHomRangeMembership_3 T γ (d i (toRingHomRangeMembership_3 T γ⁻¹ (a * b))) = a • toRingHomRangeMembership_3 T γ (d i (toRingHomRangeMembership_3 T γ⁻¹ b)) + b • toRingHomRangeMembership_3 T γ (d i (toRingHomRangeMembership_3 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aIdentity_171, aIdentity_171,
        smul_eq_mul, smul_eq_mul])
  have hRatFunc : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show toRingHomRangeMembership_3 T γ (d i (toRingHomRangeMembership_3 T γ⁻¹ (t b))) = _
    rw [hInjectiveIdentity_17, hdt]
    split_ifs <;> simp
  have h := sumIdentity_591 rfl t d hdt D' a
  simp only [hRatFunc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = toRingHomRangeMembership_3 T γ (d i a) := by show toRingHomRangeMembership_3 T γ (d i (toRingHomRangeMembership_3 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem matrixIdentity_893 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.aevalEqU m.Γ ∧ T.matrixInProof_16 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (ringHomMemRange_5 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := ringHomMemRange_5 m (I 0) l with hu
  have hJImpl : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have hexpImpl : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sumIdentity_591 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have hUpdateIdentity : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact ringHomMemRangeEq_4 m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, hexpImpl a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.integralIdentity (Function.update t i u) = T.integralIdentity t * (T.φ (d i u)) ^ T.k := by
    rw [subgroupInProof.integralIdentity, subgroupInProof.integralIdentity, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) hUpdateIdentity, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨tendstoGtAtTop, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hByIdentity_136 : tendstoGtAtTop ∈ T.aevalEqU m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← isFractionRingRingEquivOfRingEquivEq_2, hr0, map_mul, isFractionRingRingEquivOfRingEquivEq_2, m.matrixMorGt I γ hγ, ← subringEqEq_3,
      injectiveMapDivEq_3 m I t d ht hdt hγ i u (injectiveMapDivEq_5 m (inv_mem hγ) (I 0) l)]
  have hContinuousAtDistinct_2 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply hJImpl
    have hj := m.jac I t ht
    rw [subgroupInProof.integralIdentity, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨j1Impl, f1, g1, hf1, hg1, he1⟩ :=
    (T.rangeIff _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply hContinuousAtDistinct_2; rw [he1, map_zero, div_zero]
  have hMapNeZeroIffDistinct_4 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have hMulIdentity_10 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [subgroupInProof.integralIdentity, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hMapNeZeroIffDistinct_4]
  have hMapZeroIdentity_2 : T.matrixInProof_16 (T.k * (T.n + 1) + 1) (m.J I) := by
    apply matrixInProof_912 hg10 hg1
    rw [hMulIdentity_10, show T.k * (T.n + 1) + 1 + j1Impl = 1 * (T.k * (T.n + 1)) + (1 + j1Impl) by ring]
    exact matrixInProof_769 (matrixInProof_895 (m.z1Impl (I 0)) _) (matrixInProof_769 T.hNeInProof_2.2 hf1)
  have hMatrixEqBy_13 : T.matrixInProof_16 (T.k * (T.n + 1) + 1) tendstoGtAtTop := by
    obtain ⟨j2Impl, f2, g2, hf2, hg2, he2Impl⟩ := (T.rangeIff _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases hPowIdentity_37 : g2 = 0
    · have h0 : tendstoGtAtTop = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, he2Impl, hPowIdentity_37, map_zero, div_zero, mul_zero]
      rw [h0]; exact matrixInProof_792 _
    · apply matrixInProof_912 hPowIdentity_37 hg2
      have h1 : tendstoGtAtTop * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, he2Impl, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hPowIdentity_37)]
      rw [h1]; exact matrixInProof_769 hMapZeroIdentity_2 hf2
  exact ⟨tendstoGtAtTop, hByIdentity_136, hMatrixEqBy_13, by rw [hr0, mul_comm]⟩

theorem mvPolynomialIdentity_531 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem mvPolynomialIdentity_597 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) (Q : MvPolynomial m.κ AlgebraicNumbersImpl) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem matrixMvPolynomial_40 (m : T.AlgebraicNumbersMatrixIntermediate) {Q : MvPolynomial m.κ AlgebraicNumbersImpl} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.matrixInProof_16 i (MvPolynomial.aeval m.z Q) := matrixIffPow_3.2 fun s x => by
  rw [mvPolynomialIdentity_597, mvPolynomialIdentity_597]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [matrixIffPow_3.1 (m.z1Impl l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvPolynomialIdentity_531 _ _ _ hQ]

def algebraicNumbers_21 (T : subgroupInProof) : AlgebraicNumbersImpl →+* T.F :=
  toFunMapOne_16 T (T.ι.comp (algebraMap AlgebraicNumbersImpl T.R)) (fun q => (T.rangeIff _).2 ⟨0, algebraMap AlgebraicNumbersImpl T.R q, 1, matrixAlgebraMap_10 q, matrixInProof_731,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem algebraicNumbersEqAlgebraMap_4 (q : AlgebraicNumbersImpl) : T.φ (algebraicNumbers_21 T q) = T.ι (algebraMap AlgebraicNumbersImpl T.R q) := subringEq_4 T _ _ q


end aInProof_24

section aInProof_27
variable {T : subgroupInProof}

theorem powEqSum_13 (m : T.AlgebraicNumbersMatrixIntermediate) (u : T.X → T.R) (hu : ∀ x, u x ∈ T.aevalEqU m.Γ ∧ T.ev x (u x) ≠ 0) :
    ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aevalEqU m.Γ) ∧
      m.optionEquivLeftEqZero c ^ k = ∑ j, b j * u (x j) := by
  classical
  have hrep : ∀ x, ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval m.z P = u x := fun x => by
    have h1 : u x ∈ (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full _).1 (hu x).1
    exact (AlgHom.mem_range _).1 h1
  choose MvPolynomialCarrier_2 hPx using hrep
  have hmemr : ∀ c ∈ m.χ, MvPolynomial.monomial c (1 : AlgebraicNumbersImpl) ∈
      (RingHom.ker (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z) ⊔ Ideal.span (Set.range MvPolynomialCarrier_2)).radical := by
    intro c hc
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => ?_
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    by_contra hNeInProof
    have hsupp : ∀ i ∈ c.support, w i ≠ 0 := by
      intro i hi h0; apply hNeInProof
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero hi (by rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x', hx'⟩ := (m.pts w).2 ⟨⟨c, hc, hsupp⟩, fun P hP => hw P (Ideal.mem_sup_left (RingHom.mem_ker.2 hP))⟩
    have h0 := hw (MvPolynomialCarrier_2 x') (Ideal.mem_sup_right (Ideal.subset_span ⟨x', rfl⟩))
    apply (hu x').2
    rw [← hPx x', mvPolynomialIdentity_597, ← hx']
    exact h0
  have hc : ∀ c ∈ m.χ, ∃ (k : ℕ) (T' : Finset (MvPolynomial m.κ AlgebraicNumbersImpl)), (T' : Set _) ⊆ Set.range MvPolynomialCarrier_2 ∧
      ∃ p ∈ RingHom.ker (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z), ∃ q ∈ Submodule.span (MvPolynomial m.κ AlgebraicNumbersImpl) (T' : Set _),
        p + q = (MvPolynomial.monomial c (1 : AlgebraicNumbersImpl)) ^ k := by
    intro c hc
    obtain ⟨k, hk⟩ := hmemr c hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hk
    obtain ⟨T', hT', hLogLePow_13⟩ := Submodule.mem_span_finite_of_mem_span hq
    exact ⟨k, T', hT', p, hp, q, hLogLePow_13, hpq⟩
  choose! toSubringInProof inrInl isPreconnectedInProof_12 pc hpc qc hqc hpqc using hc
  let EtaleCoordinatesCondition_2 : Finset (MvPolynomial m.κ AlgebraicNumbersImpl) := m.χ.biUnion inrInl
  have hAInProof_3 : ∀ t : EtaleCoordinatesCondition_2, ∃ x, MvPolynomialCarrier_2 x = t.1 := by
    intro t
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 t.2
    exact isPreconnectedInProof_12 c hc htc
  choose matrixInProof_30 hxt using hAInProof_3
  refine ⟨EtaleCoordinatesCondition_2.card, fun j => matrixInProof_30 (EtaleCoordinatesCondition_2.equivFin.symm j), fun c hc => ?_⟩
  have hq' : qc c ∈ Submodule.span (MvPolynomial m.κ AlgebraicNumbersImpl) (EtaleCoordinatesCondition_2 : Set _) :=
    Submodule.span_mono (fun t ht => Finset.mem_biUnion.2 ⟨c, hc, ht⟩) (hqc c hc)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hq'
  refine ⟨toSubringInProof c, fun j => MvPolynomial.aeval m.z (f (EtaleCoordinatesCondition_2.equivFin.symm j).1), fun j => ?_, ?_⟩
  · exact (m.full _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  · have h1 := congrArg (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z) (hpqc c hc)
    rw [map_add, RingHom.mem_ker.1 (hpc c hc), zero_add, ← hf, map_pow, MvPolynomial.aeval_monomial, map_one,
      one_mul, map_sum] at h1
    unfold subgroupInProof.AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero
    rw [← h1, ← Finset.sum_coe_sort EtaleCoordinatesCondition_2, ← (EtaleCoordinatesCondition_2.equivFin.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    show MvPolynomial.aeval m.z (EtaleCoordinatesCondition_2.equivFin.symm j).1 = u (matrixInProof_30 (EtaleCoordinatesCondition_2.equivFin.symm j))
    rw [← hPx, hxt]

theorem subringClosureMem_2 (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (a : continuousOnFinsetSum m n) : a.u ∈ T.aevalEqU m.Γ := by
  obtain ⟨-, c, -, u', hu, hsub⟩ := a.hu
  have hclImpl : Subring.closure (algebraMap AlgebraicNumbersImpl T.R '' (a.cs : Set AlgebraicNumbersImpl) ∪ Set.range m.z) ≤
      (Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hu' : u' ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z) := hclImpl (hsub (Set.mem_insert _ _))
  have hJImpl : m.J a.I ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z) := hclImpl (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz : ∀ i, m.z i ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hmonImpl : m.optionEquivLeftEqZero c ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z) := by
    unfold subgroupInProof.AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero; rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _
  rw [hu]
  exact (m.full _).2 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hz _) hJImpl) hmonImpl) hu')

theorem subringBound_31 (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (a : continuousOnFinsetSum m n) (x : T.X) (hx : T.ev x a.u ≠ 0)
    (hz0Impl : T.ev x (m.z (a.I 0)) ≠ 0) : a.A ≤ subringInProof_413 T m.Γ x := by
  have hZImpl := valueNeZero_537 hz0Impl
  have hfz : ∀ i, m.z i ∈ T.aevalEqU m.Γ := fun i γ hγ => fullSubsetAdjoinEq m hγ i
  have hDistStrictBound : T.matrixInProof_16 a.e (m.z (a.I 0) ^ a.e) := by have h := matrixInProof_895 (m.z1Impl (a.I 0)) a.e; rwa [one_mul] at h
  have submoduleSpanInProof_54 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgebraicNumbersImpl T.R q)) '' (a.cs : Set AlgebraicNumbersImpl) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆ ((subringInProof_413 T m.Γ x).map T.φ : Set T.Ω) := by
    rintro y (rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨V, hV⟩ := RingHom.mem_range.1 ((T.rangeIff (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u)).2
        ⟨a.e, _, a.u, hDistStrictBound, a.hu.1, by rw [map_pow]⟩)
      refine Subring.mem_map.2 ⟨V, ⟨T.ev x (m.z (a.I 0) ^ a.e) / T.ev x a.u, a.e, m.z (a.I 0) ^ a.e,
        powMembership_62 (hfz _) _, a.u, subringClosureMem_2 m a, hDistStrictBound, a.hu.1, hx, ?_, div_mul_cancel₀ _ hx⟩, hV⟩
      rw [hV, div_mul_cancel₀ _ (valueNeZero_537 hx), map_pow]
    · exact Subring.mem_map.2 ⟨algebraicNumbers_21 T q, ⟨T.ev x (algebraMap AlgebraicNumbersImpl T.R q), 0, algebraMap AlgebraicNumbersImpl T.R q,
        fun γ _ => AlgEquiv.commutes _ _, 1, mapOneSubgroupMem_3, matrixAlgebraMap_10 q, matrixInProof_731, by simp,
        by rw [algebraicNumbersEqAlgebraMap_4, map_one, mul_one], by rw [map_one, mul_one]⟩, algebraicNumbersEqAlgebraMap_4 q⟩
    · exact Subring.mem_map.2 ⟨ringHomMemRange_5 m (a.I 0) i, ⟨T.ev x (m.z i) / T.ev x (m.z (a.I 0)), 1, m.z i, hfz i,
        m.z (a.I 0), hfz _, m.z1Impl i, m.z1Impl _, hz0Impl, by rw [ringHomMemRangeEq_4, div_mul_cancel₀ _ hZImpl], div_mul_cancel₀ _ hz0Impl⟩,
        ringHomMemRangeEq_4 m (a.I 0) i⟩
  intro f hf
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, hf, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 submoduleSpanInProof_54) h1)
  rwa [← T.φ.injective hbf]

theorem existsRelativeInequalityAt_9 (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (a : continuousOnFinsetSum m n) (x : T.X) (hx : T.ev x a.u ≠ 0) : ∃ ε, a.RelativeInequalityAt x ε := by
  have hz0Impl : T.ev x (m.z (a.I 0)) ≠ 0 := by
    obtain ⟨-, c, -, u', hu, -⟩ := a.hu
    rw [hu, map_mul, map_mul, map_mul] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have hCoeffMemL := subringBound_31 m a x hx hz0Impl
  exact ⟨(subringInProof_451 T m.Γ x).comp (Subring.inclusion hCoeffMemL), hx, fun f => valSubring_2 (Subring.inclusion hCoeffMemL f)⟩

theorem finiteTypeInProof_8 (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (a : continuousOnFinsetSum m n) : Algebra.FiniteType ℤ a.A := by
  classical
  have hfin : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgebraicNumbersImpl T.R q)) '' (a.cs : Set AlgebraicNumbersImpl) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))).Finite :=
    ((a.cs.finite_toSet.image _).union (Set.finite_range _)).insert _
  have hgr : ∀ y : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgebraicNumbersImpl T.R q)) '' (a.cs : Set AlgebraicNumbersImpl) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0))) : Set T.Ω), ∃ b : a.A, T.φ b = y.1 := fun y => by
    have h1 : y.1 ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure y.2
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    exact ⟨⟨b, hb⟩, hby⟩
  choose g hg using hgr
  haveI := hfin.to_subtype
  refine ⟨⟨(Set.finite_range g).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, f.2, rfl⟩
  rw [a.hA] at h1
  have h2 := (Subring.closure_le (t := (Algebra.adjoin ℤ (Set.range g)).toSubring.map (T.φ.comp a.A.subtype))).2
    (fun y hy => Subring.mem_map.2 ⟨g ⟨y, hy⟩, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩) h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 h2
  have hBEqSubtype : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← hBEqSubtype]
  exact hb

theorem algebraMapIdentity_563 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (ε : R →+* ℂ) : ∃ η : S →+* ℂ, ∀ r, η (algebraMap R S r) = ε r := by
  haveI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ε) ⊥ (by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [hinj (hr.trans (map_zero _).symm)]
    exact Ideal.zero_mem _)
  have hQP' : Q.comap (algebraMap R S) = RingHom.ker ε := hQP
  let comapAlgebraMap_12 : R ⧸ Q.comap (algebraMap R S) →+* ℂ :=
    Ideal.Quotient.lift _ ε (fun r hr => by rw [hQP'] at hr; exact hr)
  have hExpEqBy_3 : Function.Injective comapAlgebraMap_12 :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [hQP'])
  letI : Algebra (R ⧸ Q.comap (algebraMap R S)) ℂ := comapAlgebraMap_12.toAlgebra
  haveI : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hExpEqBy_3
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  let g := IsAlgClosed.lift (R := R ⧸ Q.comap (algebraMap R S)) (S := S ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
  rfl

theorem algebraicNumbersEqQ (τ : AlgebraicNumbersImpl →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ q : AlgebraicNumbersImpl, σ (τ q) = q := by
  have hmem : ∀ q : AlgebraicNumbersImpl, τ q ∈ AlgebraicNumbersImpl := fun q => by
    have h1 : IsAlgebraic ℚ (q : ℂ) := (mem_algebraicClosure_iff.1 q.2)
    have h2 : IsAlgebraic ℚ q := (Algebra.IsAlgebraic.isAlgebraic q)
    exact mem_algebraicClosure_iff.2 (h2.algHom τ.toRatAlgHom)
  let pairIdentity : AlgebraicNumbersImpl →+* AlgebraicNumbersImpl :=
    { toFun := fun q => ⟨τ q, hmem q⟩, map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ a b),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ a b) }
  let f : AlgebraicNumbersImpl →ₐ[ℚ] AlgebraicNumbersImpl := pairIdentity.toRatAlgHom
  have hf : ∀ q, ((f q : AlgebraicNumbersImpl) : ℂ) = τ q := fun q => rfl
  let τ' : AlgebraicNumbersImpl ≃ₐ[ℚ] AlgebraicNumbersImpl := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis AlgebraicNumbersImpl ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis (K := ℂ) _ hs
  let ackBound_4 : Algebra.adjoin AlgebraicNumbersImpl (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin AlgebraicNumbersImpl (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ'.symm.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ ackBound_4, fun q => ?_⟩
  have h1 : τ q = algebraMap (Algebra.adjoin AlgebraicNumbersImpl (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap AlgebraicNumbersImpl (Algebra.adjoin AlgebraicNumbersImpl (Set.range ((↑) : s → ℂ))) (τ' q)) := by
    rw [← hf q]; rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : ackBound_4 (algebraMap AlgebraicNumbersImpl _ (τ' q)) = algebraMap AlgebraicNumbersImpl (Algebra.adjoin AlgebraicNumbersImpl (Set.range ((↑) : s → ℂ))) q := by
    simp only [ackBound_4, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
    exact τ'.symm_apply_apply q
  rw [h2]; rfl


theorem isHomogeneousEqF_2 (m : T.AlgebraicNumbersMatrixIntermediate) {j : ℕ} {f : T.R} (hf : f ∈ T.aevalEqU m.Γ) (hdfImpl : T.matrixInProof_16 j f) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := fIdentity_57 hdfImpl (fun i => matrixMvPolynomial_40 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def mvPolynomialAlgebraicNumbers_4 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 : m.κ) : MvPolynomial m.κ AlgebraicNumbersImpl →+* T.F :=
  MvPolynomial.eval₂Hom (algebraicNumbers_21 T) (fun l => ringHomMemRange_5 m i0 l)

theorem mvPolynomialIdentity_447 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ AlgebraicNumbersImpl}
    (hP : P.IsHomogeneous j) : T.φ (mvPolynomialAlgebraicNumbers_4 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (algebraicNumbers_21 T) = T.ι.comp (algebraMap AlgebraicNumbersImpl T.R) := RingHom.ext fun q => algebraicNumbersEqAlgebraMap_4 q
  have hu' : (T.φ ∘ fun l => ringHomMemRange_5 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, ringHomMemRangeEq_4, div_eq_inv_mul]
  rw [mvPolynomialAlgebraicNumbers_4, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', mvPolynomialIdentity_531 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]



theorem existsInjectiveAlgebraicNumbers {F : Type} [Field F] (countableAlgebraicNumbers : AlgebraicNumbersImpl →+* F) (A : Subring F) (ε : A →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (ι : S →+* F) (j : A →+* S) (θ : S →+* ℂ) (σ : ℂ ≃+* ℂ),
      Function.Injective ι ∧ (∀ a, ι (j a) = a.1) ∧ (∀ a, θ (j a) = σ (ε a)) ∧
      ∀ q : AlgebraicNumbersImpl, IsIntegral ℤ q → ∃ s, ι s = countableAlgebraicNumbers q ∧ θ s = q := by
  classical
  let C : Set F := countableAlgebraicNumbers '' {q | IsIntegral ℤ q}
  let S0 : Subalgebra A F := Algebra.adjoin A C
  have hIsIntegralEqIsIntegralAlgebraMap : ∀ y ∈ C, IsIntegral A y := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : IsIntegral ℤ (countableAlgebraicNumbers q) := hq.map countableAlgebraicNumbers.toIntAlgHom
    exact h1.tower_top
  haveI : Algebra.IsIntegral A S0 := Algebra.IsIntegral.adjoin hIsIntegralEqIsIntegralAlgebraMap
  have hinj : Function.Injective (algebraMap A S0) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨η, hη⟩ := algebraMapIdentity_563 (R := A) (S := S0) hinj ε
  let O := integralClosure ℤ AlgebraicNumbersImpl
  have hO : ∀ q : O, countableAlgebraicNumbers (algebraMap O AlgebraicNumbersImpl q) ∈ S0 := fun q => Algebra.subset_adjoin ⟨q.1, q.2, rfl⟩
  let padicAlgCl_21 : O →+* S0 := (countableAlgebraicNumbers.comp (algebraMap O AlgebraicNumbersImpl)).codRestrict S0 hO
  let g : O →+* ℂ := η.comp padicAlgCl_21
  have hk : RingHom.ker g = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ) (by
    ext n
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, eq_intCast, map_intCast,
      Int.cast_eq_zero])
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).2 hk
  haveI : Algebra.IsAlgebraic ℤ AlgebraicNumbersImpl := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicNumbersImpl)).mpr inferInstance
  haveI : IsFractionRing O AlgebraicNumbersImpl := integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := AlgebraicNumbersImpl)
    (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
  let τ : AlgebraicNumbersImpl →+* ℂ := IsFractionRing.lift hg
  obtain ⟨σ, hσ⟩ := algebraicNumbersEqQ τ
  refine ⟨S0, inferInstance, S0.val.toRingHom, algebraMap A S0, σ.toRingHom.comp η, σ, Subtype.val_injective,
    fun a => rfl, fun a => by simp [hη], fun q hq => ⟨⟨countableAlgebraicNumbers q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩, rfl, ?_⟩⟩
  have h1 : τ (algebraMap O AlgebraicNumbersImpl ⟨q, hq⟩) = g ⟨q, hq⟩ := IsFractionRing.lift_algebraMap hg _
  have h2 : g ⟨q, hq⟩ = η ⟨countableAlgebraicNumbers q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩ := rfl
  show σ (η _) = _
  rw [← h2, ← h1]
  exact hσ q

theorem isAlgebraicAlgebraicNumbers_2 : Algebra.IsAlgebraic ℤ AlgebraicNumbersImpl :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicNumbersImpl)).mpr inferInstance

theorem qIdentity_32 {F S : Type} [Field F] [CommRing S] (countableAlgebraicNumbers : AlgebraicNumbersImpl →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hι : Function.Injective ι) (hint : ∀ q : AlgebraicNumbersImpl, IsIntegral ℤ q → ∃ s, ι s = countableAlgebraicNumbers q ∧ θ s = q)
    (q : AlgebraicNumbersImpl) (s : S) (hs : ι s = countableAlgebraicNumbers q) : θ s = q := by
  haveI := isAlgebraicAlgebraicNumbers_2
  obtain ⟨y, hy, hyqImpl⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) q).exists_integral_multiple
  obtain ⟨s', hs', hIcoMembership⟩ := hint _ hyqImpl
  have h1 : ι ((y : S) * s) = ι s' := by rw [map_mul, map_intCast, hs, hs', zsmul_eq_mul, map_mul, map_intCast]
  have h2 := congrArg θ (hι h1)
  rw [map_mul, map_intCast, hIcoMembership, zsmul_eq_mul] at h2
  have h3 : (((y : AlgebraicNumbersImpl) * q : AlgebraicNumbersImpl) : ℂ) = (y : ℂ) * (q : ℂ) := by push_cast; rfl
  rw [h3] at h2
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy) h2

theorem nNeMvPolynomial_5 {F S κ : Type} [Field F] [CommRing S] [Fintype κ] (countableAlgebraicNumbers : AlgebraicNumbersImpl →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hint : ∀ q : AlgebraicNumbersImpl, IsIntegral ℤ q → ∃ s, ι s = countableAlgebraicNumbers q ∧ θ s = q) (u : κ → S) (P : MvPolynomial κ AlgebraicNumbersImpl) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * MvPolynomial.eval₂ countableAlgebraicNumbers (ι ∘ u) P ∧
      θ s = N * MvPolynomial.aeval (θ ∘ u) P := by
  classical
  haveI := isAlgebraicAlgebraicNumbers_2
  obtain ⟨N, hN, hNi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (P.support.image fun c => P.coeff c)
  choose! sf hsf1 aInProof_10 using hint
  refine ⟨N, hN, ∑ c ∈ P.support, sf (N • P.coeff c) * ∏ l, u l ^ c l, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := hNi _ (Finset.mem_image_of_mem _ hc)
    rw [map_mul, hsf1 _ hi]
    simp only [map_prod, map_pow, zsmul_eq_mul, map_mul, map_intCast, Function.comp_apply]
    ring
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := hNi _ (Finset.mem_image_of_mem _ hc)
    have h3 : ((N • P.coeff c : AlgebraicNumbersImpl) : ℂ) = (N : ℂ) * algebraMap AlgebraicNumbersImpl ℂ (P.coeff c) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [map_mul, aInProof_10 _ hi, h3]
    simp only [map_prod, map_pow, Function.comp_apply]
    ring


theorem f1EqF2 (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (a : continuousOnFinsetSum m n) (f1 f2 : a.A →+* ℂ)
    (hV : ∀ b : a.A, T.φ b = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u → f1 b = f2 b)
    (hc : ∀ q ∈ a.cs, ∀ b : a.A, T.φ b = T.ι (algebraMap AlgebraicNumbersImpl T.R q) → f1 b = f2 b)
    (hz : ∀ i, ∀ b : a.A, T.φ b = T.ι (m.z i) / T.ι (m.z (a.I 0)) → f1 b = f2 b) : f1 = f2 := by
  have submoduleSpanInProof_54 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgebraicNumbersImpl T.R q)) '' (a.cs : Set AlgebraicNumbersImpl) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆
      (((f1.eqLocus f2).map (T.φ.comp a.A.subtype) : Subring T.Ω) : Set T.Ω) := by
    intro y hy
    have h1 : y ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure hy
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    refine Subring.mem_map.2 ⟨⟨b, hb⟩, ?_, hby⟩
    show f1 ⟨b, hb⟩ = f2 ⟨b, hb⟩
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
    · exact hV _ hby
    · exact hc q hq _ hby
    · exact hz i _ hby
  ext f
  have h1 : T.φ f.1 ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f.1, f.2, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 submoduleSpanInProof_54) h1)
  have hBEqSubtype : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← hBEqSubtype]
  exact hb

theorem existsRelativeInequalityAtToRingHom (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (a : continuousOnFinsetSum m n) (hu0 : a.u ≠ 0) (ε : a.A →+* ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.RelativeInequalityAt x (σ.toRingHom.comp ε) := by
  classical
  obtain ⟨S, _, ι, j, θ, σ, hι, hMapNeZeroDistinct, naturalInProof_59, hint⟩ := existsInjectiveAlgebraicNumbers (algebraicNumbers_21 T) a.A ε
  have hcst := qIdentity_32 (algebraicNumbers_21 T) ι θ hι hint
  obtain ⟨maxInProof_112, c, hc, u', hu, hsub⟩ := a.hu
  have hAInProof_8 : m.z (a.I 0) ≠ 0 := by
    intro h; apply hu0; rw [hu, h, zero_mul, zero_mul, zero_mul]
  have hZImpl : T.ι (m.z (a.I 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hAInProof_8
  have hU : T.ι a.u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hu0
  have hul : ∀ l, ringHomMemRange_5 m (a.I 0) l ∈ a.A := fun l => by
    have h1 : T.ι (m.z l) / T.ι (m.z (a.I 0)) ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective (hbe.trans (ringHomMemRangeEq_4 m (a.I 0) l).symm)]
  let uS : m.κ → S := fun l => j ⟨ringHomMemRange_5 m (a.I 0) l, hul l⟩
  let W : m.κ → ℂ := θ ∘ uS
  have hSymmetric : (ι ∘ uS) = fun l => ringHomMemRange_5 m (a.I 0) l := funext fun l => hMapNeZeroDistinct _
  have hvalImpl : ∀ P, ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * mvPolynomialAlgebraicNumbers_4 m (a.I 0) P ∧ θ s = N * MvPolynomial.aeval W P := by
    intro P
    obtain ⟨N, hN, s, h1, h2⟩ := nNeMvPolynomial_5 (algebraicNumbers_21 T) ι θ hint uS P
    exact ⟨N, hN, s, by rw [h1, hSymmetric]; rfl, h2⟩
  have hzeroImpl : ∀ P, mvPolynomialAlgebraicNumbers_4 m (a.I 0) P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    obtain ⟨N, hN, s, h1, h2⟩ := hvalImpl P
    rw [hP, mul_zero, ← map_zero ι] at h1
    rw [hι h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Int.cast_ne_zero.2 hN)
  have hrel : ∀ P : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    have hsum : (0 : T.R) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, -⟩ := fIdentity_57 (matrixInProof_792 0)
      (fun i => matrixMvPolynomial_40 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun i hi => hzeroImpl _ ?_
    have h2 := h1 i hi
    rw [ite_self] at h2
    apply T.φ.injective
    rw [mvPolynomialIdentity_447 m (a.I 0) hZImpl (MvPolynomial.homogeneousComponent_isHomogeneous i P), h2, map_zero, zero_div, map_zero]
  obtain ⟨addSubgroupInProof_6, hPe, hAddSubgroup_2⟩ := isHomogeneousEqF_2 m (subringClosureMem_2 m a) maxInProof_112
  obtain ⟨V, hAlgebraMapMemA, hAInProof_23⟩ : ∃ V ∈ a.A, T.φ V = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u := by
    have h1 : T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert _ _)
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    exact ⟨b, hb, hbe⟩
  have hProjIdentity : V * mvPolynomialAlgebraicNumbers_4 m (a.I 0) addSubgroupInProof_6 = 1 := T.φ.injective (by
    rw [map_mul, hAInProof_23, mvPolynomialIdentity_447 m (a.I 0) hZImpl hPe, hAddSubgroup_2, map_one]
    field_simp)
  have hMvPolynomialIdentity_121 : θ (j ⟨V, hAlgebraMapMemA⟩) * MvPolynomial.aeval W addSubgroupInProof_6 = 1 := by
    obtain ⟨N, hN, s, h1, h2⟩ := hvalImpl addSubgroupInProof_6
    have h3 : ι (j ⟨V, hAlgebraMapMemA⟩ * s) = ι (N : S) := by
      rw [map_mul, hMapNeZeroDistinct, h1, map_intCast]
      show V * ((N : T.F) * mvPolynomialAlgebraicNumbers_4 m (a.I 0) addSubgroupInProof_6) = N
      rw [mul_left_comm, hProjIdentity, mul_one]
    have h4 := congrArg θ (hι h3)
    rw [map_mul, h2, map_intCast, mul_left_comm] at h4
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (h4.trans (mul_one _).symm)
  have hMvPolynomialNeRightNeZeroOfMulEq : MvPolynomial.aeval W addSubgroupInProof_6 ≠ 0 := right_ne_zero_of_mul_eq_one hMvPolynomialIdentity_121
  have hclImpl : Subring.closure (algebraMap AlgebraicNumbersImpl T.R '' (a.cs : Set AlgebraicNumbersImpl) ∪ Set.range m.z) ≤
      (Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have aevalEqEvalEval : ∀ y ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z), ∃ Q : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval m.z Q = y := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact (AlgHom.mem_range _).1 hy
  obtain ⟨IsNoetherianRingIsAlgebraicCondition, hQ1Impl⟩ := aevalEqEvalEval _ (hclImpl (hsub (Set.mem_insert _ _)))
  obtain ⟨valuationSubringInProof_4, hQ2Impl⟩ := aevalEqEvalEval _ (hclImpl (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hAsIdealIff : MvPolynomial.aeval m.z (MvPolynomial.X (a.I 0) * valuationSubringInProof_4 * MvPolynomial.monomial c 1 * IsNoetherianRingIsAlgebraicCondition) = a.u := by
    rw [hu, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hQ1Impl, hQ2Impl, MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
  have hMvPolynomialIdentity_62 : MvPolynomial.aeval W (MvPolynomial.X (a.I 0) * valuationSubringInProof_4 * MvPolynomial.monomial c 1 * IsNoetherianRingIsAlgebraicCondition) =
      MvPolynomial.aeval W addSubgroupInProof_6 := by
    have h1 := hrel (MvPolynomial.X (a.I 0) * valuationSubringInProof_4 * MvPolynomial.monomial c 1 * IsNoetherianRingIsAlgebraicCondition - addSubgroupInProof_6)
      (by rw [map_sub, hAsIdealIff, hAddSubgroup_2, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have hmonImpl : ∀ i ∈ c.support, W i ≠ 0 := by
    have h1 := hMvPolynomialIdentity_62 ▸ hMvPolynomialNeRightNeZeroOfMulEq
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul] at h1
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    intro i hi h
    rw [Finsupp.prod_ne_zero_iff] at h2
    exact h2 i hi (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
  obtain ⟨x, hx⟩ := (m.pts W).2 ⟨⟨c, hc, hmonImpl⟩, hrel⟩
  have hAevalIdentity_41 : ∀ P, T.ev x (MvPolynomial.aeval m.z P) = MvPolynomial.aeval W P := fun P => by
    rw [mvPolynomialIdentity_597, hx]
  have hxu : T.ev x a.u ≠ 0 := by rw [← hAddSubgroup_2, hAevalIdentity_41]; exact hMvPolynomialNeRightNeZeroOfMulEq
  have hWx : ∀ i, W i = T.ev x (m.z i) := fun i => congrFun hx i
  have hPolynomialGtAlgebraMap : W (a.I 0) = 1 := by
    have h1 : ringHomMemRange_5 m (a.I 0) (a.I 0) = 1 := T.φ.injective (by rw [ringHomMemRangeEq_4, div_self hZImpl, map_one])
    have h2 : (⟨ringHomMemRange_5 m (a.I 0) (a.I 0), hul _⟩ : a.A) = 1 := Subtype.ext h1
    show θ (j ⟨_, hul _⟩) = 1
    rw [h2, map_one, map_one]
  have hx0 : T.ev x (m.z (a.I 0)) = 1 := by rw [← hWx, hPolynomialGtAlgebraMap]
  have hz0Impl : T.ev x (m.z (a.I 0)) ≠ 0 := by rw [hx0]; exact one_ne_zero
  have hCoeffMemL := subringBound_31 m a x hxu hz0Impl
  have hfz : ∀ i, m.z i ∈ T.aevalEqU m.Γ := fun i γ hγ => fullSubsetAdjoinEq m hγ i
  have key : ∀ b : a.A, Val m.Γ x b.1 (σ (ε b)) →
      ((subringInProof_451 T m.Γ x).comp (Subring.inclusion hCoeffMemL)) b = (σ.toRingHom.comp ε) b :=
    fun b hb => cIdentity_41 (valSubring_2 (Subring.inclusion hCoeffMemL b)) hb
  have heq : (subringInProof_451 T m.Γ x).comp (Subring.inclusion hCoeffMemL) = σ.toRingHom.comp ε := by
    refine f1EqF2 m a _ _ (fun b hb => key b ?_) (fun q hq b hb => key b ?_) (fun i b hb => key b ?_)
    · have hbV : b = ⟨V, hAlgebraMapMemA⟩ := Subtype.ext (T.φ.injective (hb.trans hAInProof_23.symm))
      have hDistStrictBound : T.matrixInProof_16 a.e (m.z (a.I 0) ^ a.e) := by have h := matrixInProof_895 (m.z1Impl (a.I 0)) a.e; rwa [one_mul] at h
      refine ⟨a.e, _, powMembership_62 (hfz _) _, a.u, subringClosureMem_2 m a, hDistStrictBound, maxInProof_112, hxu, ?_, ?_⟩
      · rw [hb, div_mul_cancel₀ _ hU, map_pow]
      · rw [← naturalInProof_59, hbV, ← hAddSubgroup_2, hAevalIdentity_41, hMvPolynomialIdentity_121, map_pow, hx0, one_pow]
    · have hbq : b.1 = algebraicNumbers_21 T q := T.φ.injective (hb.trans (algebraicNumbersEqAlgebraMap_4 q).symm)
      have hθ : θ (j b) = q := hcst q (j b) (by rw [hMapNeZeroDistinct]; exact hbq)
      refine ⟨0, algebraMap AlgebraicNumbersImpl T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, mapOneSubgroupMem_3, matrixAlgebraMap_10 q, matrixInProof_731,
        by rw [map_one]; exact one_ne_zero, by rw [hb, map_one, mul_one], ?_⟩
      rw [← naturalInProof_59, hθ, map_one, mul_one, AlgHom.commutes]
      rfl
    · have hbu : b = ⟨ringHomMemRange_5 m (a.I 0) i, hul i⟩ :=
        Subtype.ext (T.φ.injective (hb.trans (ringHomMemRangeEq_4 m (a.I 0) i).symm))
      refine ⟨1, m.z i, hfz i, m.z (a.I 0), hfz _, m.z1Impl i, m.z1Impl _, hz0Impl, by rw [hb, div_mul_cancel₀ _ hZImpl], ?_⟩
      rw [← naturalInProof_59, hbu, hx0, mul_one]
      exact hWx i
  refine ⟨σ, x, hxu, fun f => ?_⟩
  have h := RingHom.congr_fun heq f
  rw [← h]
  exact valSubring_2 (Subring.inclusion hCoeffMemL f)

end aInProof_27

theorem finiteTypeInProof : FamIsAlgClosedCondition := fun T m n =>
  ⟨fun a => ⟨finiteTypeInProof_8 m a, existsRelativeInequalityAt_9 m a, fun hu0 ε => existsRelativeInequalityAtToRingHom m a hu0 ε⟩, fun u hu => powEqSum_13 m u hu⟩

end PureShimura.IntegralLieConnections
