import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections

open GradedRingModels (subgroupInProof AlgebraicNumbersImpl MvPolynomialIsHomogeneousCondition)

section aInProof_26
variable {T : subgroupInProof}

theorem matrixIffPow_4 {j : ℕ} {f : T.R} : T.matrixInProof_16 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem matrixInProof_808 (j : ℕ) : T.matrixInProof_16 j 0 := matrixIffPow_4.2 fun s x => by simp

theorem matrixInProof_869 : T.matrixInProof_16 0 1 := matrixIffPow_4.2 fun s x => by simp

theorem matrixAlgebraMap_13 (q : AlgebraicNumbersImpl) : T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R q) := matrixIffPow_4.2 fun s x => by simp

theorem matrixInProof_449 {i j : ℕ} {f g : T.R} (hf : T.matrixInProof_16 i f) (hg : T.matrixInProof_16 j g) : T.matrixInProof_16 (i + j) (f * g) :=
  matrixIffPow_4.2 fun s x => by rw [map_mul, map_mul, matrixIffPow_4.1 hf s x, matrixIffPow_4.1 hg s x, pow_add]; ring

theorem matrixInProof_751 {j : ℕ} {f g : T.R} (hf : T.matrixInProof_16 j f) (hg : T.matrixInProof_16 j g) : T.matrixInProof_16 j (f + g) :=
  matrixIffPow_4.2 fun s x => by rw [map_add, map_add, matrixIffPow_4.1 hf s x, matrixIffPow_4.1 hg s x]; ring

theorem matrixInProof_790 {j : ℕ} {f : T.R} (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (-f) :=
  matrixIffPow_4.2 fun s x => by rw [map_neg, map_neg, matrixIffPow_4.1 hf s x]; ring

theorem matrixInProof_602 {j : ℕ} {f : T.R} (hf : T.matrixInProof_16 j f) (n : ℕ) : T.matrixInProof_16 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (matrixInProof_869 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact matrixInProof_449 ih hf

theorem fEqZero_44 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgebraicNumbersImpl id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgebraicNumbersImpl).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem aIdentity_153 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem fIdentity_28 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.matrixInProof_16 j f) (hg : ∀ i, T.matrixInProof_16 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply aIdentity_153 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := matrixIffPow_4.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [matrixIffPow_4.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => fEqZero_44 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply fEqZero_44; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply fEqZero_44; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem matrixInProof_698 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.matrixInProof_16 j g) (hagImpl : T.matrixInProof_16 (l + j) (a * g)) : T.matrixInProof_16 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.grImpl a
  have hzeroImpl : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi hilImpl
    have hm : c i * g = 0 := by
      apply fEqZero_44; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (aIdentity_153 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg hilImpl, zero_mul]
        · intro s hs
          have e1 := matrixIffPow_4.1 hagImpl (Units.mk0 s hs) x
          have e2 := matrixIffPow_4.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have e3Impl : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [matrixIffPow_4.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := e3Impl
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi hilImpl => hzeroImpl i hi hilImpl)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => hzeroImpl i hi (fun h => hl (h ▸ hi)))]
    exact matrixInProof_808 l

theorem mulMembership_50 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aevalEqU A) (hg : g ∈ T.aevalEqU A) : f * g ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem addMembership_64 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aevalEqU A) (hg : g ∈ T.aevalEqU A) : f + g ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem mapNegSubgroupMem_3 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aevalEqU A) : -f ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem mapOneSubgroupMem_2 {A : Subgroup T.G} : (1 : T.R) ∈ T.aevalEqU A := fun γ _ => map_one _
theorem mapZeroSubgroupMem_3 {A : Subgroup T.G} : (0 : T.R) ∈ T.aevalEqU A := fun γ _ => map_zero _
theorem powMembership_83 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aevalEqU A) (n : ℕ) : f ^ n ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem fMemBot_3 (f : T.R) : f ∈ T.aevalEqU ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem cIdentity_49 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem valInProof_26 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hdfImpl_2, hMaxEqBy_3, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, addMembership_64 (mulMembership_50 hf hg') (mulMembership_50 hf' hg), g * g', mulMembership_50 hg hg',
    matrixInProof_751 (matrixInProof_449 hdfImpl hMaxEqBy_3) (by rw [add_comm]; exact matrixInProof_449 hdfImpl_2 torsionPoints), matrixInProof_449 torsionPoints hMaxEqBy_3,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem valInProof_29 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hdfImpl_2, hMaxEqBy_3, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', mulMembership_50 hf hf', g * g', mulMembership_50 hg hg', matrixInProof_449 hdfImpl hdfImpl_2, matrixInProof_449 torsionPoints hMaxEqBy_3,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem valInProof_16 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  refine ⟨j, -f, mapNegSubgroupMem_3 hf, g, hg, matrixInProof_790 hdfImpl, torsionPoints, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem valInProof_33 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, mapZeroSubgroupMem_3, 1, mapOneSubgroupMem_2, matrixInProof_808 0, matrixInProof_869, by simp, by simp, by simp⟩

theorem valInProof_18 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, mapOneSubgroupMem_2, 1, mapOneSubgroupMem_2, matrixInProof_869, matrixInProof_869, by simp, by simp, by simp⟩

theorem valInProof_20 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have rEqZero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply rEqZero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, torsionPoints, hdfImpl, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end aInProof_26

def subringInProof_356 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valInProof_29 h h'⟩
  one_mem' := ⟨1, valInProof_18⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valInProof_26 h h'⟩
  zero_mem' := ⟨0, valInProof_33⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, valInProof_16 h⟩

theorem subringIffVal_2 {T : subgroupInProof} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ subringInProof_356 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def subringInProof_340 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : subringInProof_356 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := cIdentity_49 (Classical.choose_spec (subringInProof_356 T A x).one_mem) valInProof_18
  map_mul' a b := cIdentity_49 (Classical.choose_spec (a * b).2) (valInProof_29 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := cIdentity_49 (Classical.choose_spec (subringInProof_356 T A x).zero_mem) valInProof_33
  map_add' a b := cIdentity_49 (Classical.choose_spec (a + b).2) (valInProof_26 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem valSubring_3 {T : subgroupInProof} {A : Subgroup T.G} {x : T.X} (a : subringInProof_356 T A x) : Val A x a.1 (subringInProof_340 T A x a) :=
  Classical.choose_spec a.2

theorem lMembership_5 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨subringInProof_356 T A x, subringInProof_340 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, cIdentity_49 (valSubring_3 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact valSubring_3 ⟨a, ha⟩
  · intro a ha; exact ⟨_, valInProof_20 (valSubring_3 a) ha⟩

def ringHomMemRange_6 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem ringHomMemRangeEq_5 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomMemRange_6 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def toFunMapOne_13 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := ringHomMemRange_6 T Ψ h
  map_one' := T.φ.injective (by rw [ringHomMemRangeEq_5, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [ringHomMemRangeEq_5, map_mul, map_mul, ringHomMemRangeEq_5, ringHomMemRangeEq_5])
  map_zero' := T.φ.injective (by rw [ringHomMemRangeEq_5, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [ringHomMemRangeEq_5, map_add, map_add, ringHomMemRangeEq_5, ringHomMemRangeEq_5])

theorem subringEq_3 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (toFunMapOne_13 T Ψ h s) = Ψ s := ringHomMemRangeEq_5 T Ψ h s

section aInProof_20
variable {T : subgroupInProof}

def toRingEquivInProof (T : subgroupInProof) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem isFractionRingRingEquivOfRingEquivEq_3 (g : T.G) (r : T.R) : toRingEquivInProof T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rIdentity_25 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem yIdentity_98 (g : T.G) (y : T.Ω) : toRingEquivInProof T g (toRingEquivInProof T g⁻¹ y) = y := by
  have : ((toRingEquivInProof T g).toRingHom.comp (toRingEquivInProof T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [isFractionRingRingEquivOfRingEquivEq_3, isFractionRingRingEquivOfRingEquivEq_3, rIdentity_25]
  exact congrArg (fun ψ => ψ y) this

theorem smulInvSmulEq_4 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.algebraicNumbersIdentity g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem matrixInProof_777 {j : ℕ} {f : T.R} (g : T.G) (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (T.ρ g f) :=
  matrixIffPow_4.2 fun s x => by rw [smulInvSmulEq_4, smulInvSmulEq_4, T.mvPolynomialNeAeval, matrixIffPow_4.1 hf]

theorem rangeMembership_35 (g : T.G) (a : T.F) : toRingEquivInProof T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.rangeIff (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.rangeIff _).2 ⟨j, T.ρ g f, T.ρ g h, matrixInProof_777 g hf, matrixInProof_777 g hh, ?_⟩
  rw [ha, map_div₀, isFractionRingRingEquivOfRingEquivEq_3, isFractionRingRingEquivOfRingEquivEq_3]

def toRingHomRangeMembership (T : subgroupInProof) (g : T.G) : T.F →+* T.F :=
  toFunMapOne_13 T ((toRingEquivInProof T g).toRingHom.comp T.φ) (fun a => rangeMembership_35 g a)

theorem subringEqEq (g : T.G) (a : T.F) : T.φ (toRingHomRangeMembership T g a) = toRingEquivInProof T g (T.φ a) :=
  subringEq_3 T _ _ a

theorem valIff_2 (T : subgroupInProof) : ∀ g : T.G, ∃ π, PbImpl g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨toRingHomRangeMembership T g⁻¹, fun a => subringEqEq g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, hdfImpl, hDenLeH, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, fMemBot_3 _, T.ρ g h, fMemBot_3 _, matrixInProof_777 g hdfImpl, matrixInProof_777 g hDenLeH,
      by rwa [T.algebraicNumbersIdentity], ?_, by rw [T.algebraicNumbersIdentity, T.algebraicNumbersIdentity]; exact hc⟩
    rw [subringEqEq] at ha
    have := congrArg (toRingEquivInProof T g) ha
    rwa [map_mul, yIdentity_98, isFractionRingRingEquivOfRingEquivEq_3, isFractionRingRingEquivOfRingEquivEq_3] at this
  · rintro ⟨j, f, -, h, -, hdfImpl, hDenLeH, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, fMemBot_3 _, T.ρ g⁻¹ h, fMemBot_3 _, matrixInProof_777 g⁻¹ hdfImpl, matrixInProof_777 g⁻¹ hDenLeH,
      by rwa [smulInvSmulEq_4, inv_inv], ?_, by rw [smulInvSmulEq_4, smulInvSmulEq_4, inv_inv]; exact hc⟩
    rw [subringEqEq, ← isFractionRingRingEquivOfRingEquivEq_3, ← isFractionRingRingEquivOfRingEquivEq_3, ← map_mul, ha]

theorem valueNeZero_625 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem rangeMembership_33 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.rangeIff _).2 ⟨1, m.z l, m.z i0, m.z1Impl l, m.z1Impl i0, rfl⟩

def ringHomMemRange (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (rangeMembership_33 m i0 l))

theorem ringHomMemRangeEq (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.φ (ringHomMemRange m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (rangeMembership_33 m i0 l))

theorem sumIdentity_553 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem reprIdentity_42 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sumIdentity_553]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sumIdentity_567 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, reprIdentity_42 (d i) (t b)]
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
        rw [reprIdentity_42 D (t j), reprIdentity_42 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (reprIdentity_42 D a).symm

theorem existsSubalgebra_8 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) : ∃ c : subalgebraInProof_5 m T.n, c.subalgebraInProof x := by
  obtain ⟨I, hI, -⟩ := m.imm x
  let t : Fin T.n → T.F := fun b => ringHomMemRange m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => ringHomMemRangeEq m (I 0) (I b.succ))
    rw [subgroupInProof.integralIdentity, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨ringHomMemRangeEq m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sumIdentity_553]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem valueEqZero_762 {K : Type} [Field K] (ψ : AlgebraicNumbersImpl →+* K) (D : Derivation ℤ K K) (q : AlgebraicNumbersImpl) : D (ψ q) = 0 := by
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

theorem fullSubsetAdjoinEq_2 (m : T.AlgebraicNumbersMatrixIntermediate) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem injectiveMapDivEq (m : T.AlgebraicNumbersMatrixIntermediate) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : toRingHomRangeMembership T γ (ringHomMemRange m i0 l) = ringHomMemRange m i0 l :=
  T.φ.injective (by rw [subringEqEq, ringHomMemRangeEq, map_div₀, isFractionRingRingEquivOfRingEquivEq_3, isFractionRingRingEquivOfRingEquivEq_3, fullSubsetAdjoinEq_2 m hγ, fullSubsetAdjoinEq_2 m hγ])

theorem aIdentity_157 (γ : T.G) (a : T.F) : toRingHomRangeMembership T γ (toRingHomRangeMembership T γ⁻¹ a) = a :=
  T.φ.injective (by rw [subringEqEq, subringEqEq, yIdentity_98])

theorem injectiveMapDivEq_4 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : toRingHomRangeMembership T γ⁻¹ a = a) : toRingHomRangeMembership T γ (d i a) = d i a := by
  have hInjectiveIdentity_17 : ∀ b, toRingHomRangeMembership T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [subringEqEq, ht, map_div₀, isFractionRingRingEquivOfRingEquivEq_3, isFractionRingRingEquivOfRingEquivEq_3, fullSubsetAdjoinEq_2 m (inv_mem hγ), fullSubsetAdjoinEq_2 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => toRingHomRangeMembership T γ (d i (toRingHomRangeMembership T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show toRingHomRangeMembership T γ (d i (toRingHomRangeMembership T γ⁻¹ (a * b))) = a • toRingHomRangeMembership T γ (d i (toRingHomRangeMembership T γ⁻¹ b)) + b • toRingHomRangeMembership T γ (d i (toRingHomRangeMembership T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aIdentity_157, aIdentity_157,
        smul_eq_mul, smul_eq_mul])
  have hRatFunc : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show toRingHomRangeMembership T γ (d i (toRingHomRangeMembership T γ⁻¹ (t b))) = _
    rw [hInjectiveIdentity_17, hdt]
    split_ifs <;> simp
  have h := sumIdentity_567 rfl t d hdt D' a
  simp only [hRatFunc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = toRingHomRangeMembership T γ (d i a) := by show toRingHomRangeMembership T γ (d i (toRingHomRangeMembership T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem matrixIdentity_627 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.aevalEqU m.Γ ∧ T.matrixInProof_16 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (ringHomMemRange m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := ringHomMemRange m (I 0) l with hu
  have hJImpl : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have hexpImpl : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sumIdentity_567 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have hUpdateIdentity : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact ringHomMemRangeEq m (I 0) l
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
    rw [← isFractionRingRingEquivOfRingEquivEq_3, hr0, map_mul, isFractionRingRingEquivOfRingEquivEq_3, m.matrixMorGt I γ hγ, ← subringEqEq,
      injectiveMapDivEq_4 m I t d ht hdt hγ i u (injectiveMapDivEq m (inv_mem hγ) (I 0) l)]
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
    apply matrixInProof_698 hg10 hg1
    rw [hMulIdentity_10, show T.k * (T.n + 1) + 1 + j1Impl = 1 * (T.k * (T.n + 1)) + (1 + j1Impl) by ring]
    exact matrixInProof_449 (matrixInProof_602 (m.z1Impl (I 0)) _) (matrixInProof_449 T.hNeInProof_2.2 hf1)
  have hMatrixEqBy_13 : T.matrixInProof_16 (T.k * (T.n + 1) + 1) tendstoGtAtTop := by
    obtain ⟨j2Impl, f2, g2, hf2, hg2, he2Impl⟩ := (T.rangeIff _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases hPowIdentity_37 : g2 = 0
    · have h0 : tendstoGtAtTop = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, he2Impl, hPowIdentity_37, map_zero, div_zero, mul_zero]
      rw [h0]; exact matrixInProof_808 _
    · apply matrixInProof_698 hPowIdentity_37 hg2
      have h1 : tendstoGtAtTop * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, he2Impl, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hPowIdentity_37)]
      rw [h1]; exact matrixInProof_449 hMapZeroIdentity_2 hf2
  exact ⟨tendstoGtAtTop, hByIdentity_136, hMatrixEqBy_13, by rw [hr0, mul_comm]⟩

theorem mvPolynomialIdentity_325 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem mvPolynomialIdentity_253 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) (Q : MvPolynomial m.κ AlgebraicNumbersImpl) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem matrixMvPolynomial_26 (m : T.AlgebraicNumbersMatrixIntermediate) {Q : MvPolynomial m.κ AlgebraicNumbersImpl} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.matrixInProof_16 i (MvPolynomial.aeval m.z Q) := matrixIffPow_4.2 fun s x => by
  rw [mvPolynomialIdentity_253, mvPolynomialIdentity_253]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [matrixIffPow_4.1 (m.z1Impl l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvPolynomialIdentity_325 _ _ _ hQ]

def algebraicNumbers_6 (T : subgroupInProof) : AlgebraicNumbersImpl →+* T.F :=
  toFunMapOne_13 T (T.ι.comp (algebraMap AlgebraicNumbersImpl T.R)) (fun q => (T.rangeIff _).2 ⟨0, algebraMap AlgebraicNumbersImpl T.R q, 1, matrixAlgebraMap_13 q, matrixInProof_869,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem algebraicNumbersEqAlgebraMap_3 (q : AlgebraicNumbersImpl) : T.φ (algebraicNumbers_6 T q) = T.ι (algebraMap AlgebraicNumbersImpl T.R q) := subringEq_3 T _ _ q


end aInProof_20

section aInProof_16
variable {T : subgroupInProof}

def algebraicNumbers_19 {σ : Type} (P : MvPolynomial σ AlgebraicNumbersImpl) : Finset AlgebraicNumbersImpl := P.support.image fun s => P.coeff s

theorem coeffMemAlgebraicNumbers_3 {σ : Type} (P : MvPolynomial σ AlgebraicNumbersImpl) {s : σ →₀ ℕ} (hs : s ∈ P.support) : P.coeff s ∈ algebraicNumbers_19 P :=
  Finset.mem_image_of_mem _ hs

theorem matrixMemProd {ι : Type} (s : Finset ι) (j : ι → ℕ) (g : ι → T.R) (h : ∀ i ∈ s, T.matrixInProof_16 (j i) (g i)) :
    T.matrixInProof_16 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (matrixInProof_869 (T := T))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact matrixInProof_449 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isHomogeneousEqF (m : T.AlgebraicNumbersMatrixIntermediate) {j : ℕ} {f : T.R} (hf : f ∈ T.aevalEqU m.Γ) (hdfImpl : T.matrixInProof_16 j f) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := fIdentity_28 hdfImpl (fun i => matrixMvPolynomial_26 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def mvPolynomialAlgebraicNumbers_2 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 : m.κ) : MvPolynomial m.κ AlgebraicNumbersImpl →+* T.F :=
  MvPolynomial.eval₂Hom (algebraicNumbers_6 T) (fun l => ringHomMemRange m i0 l)

theorem mvPolynomialIdentity_264 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ AlgebraicNumbersImpl}
    (hP : P.IsHomogeneous j) : T.φ (mvPolynomialAlgebraicNumbers_2 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (algebraicNumbers_6 T) = T.ι.comp (algebraMap AlgebraicNumbersImpl T.R) := RingHom.ext fun q => algebraicNumbersEqAlgebraMap_3 q
  have hu' : (T.φ ∘ fun l => ringHomMemRange m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, ringHomMemRangeEq, div_eq_inv_mul]
  rw [mvPolynomialAlgebraicNumbers_2, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', mvPolynomialIdentity_325 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]

theorem bMembership_14 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 : m.κ) (cs : Finset AlgebraicNumbersImpl) (B : Subring T.F) (hc : ∀ q ∈ cs, algebraicNumbers_6 T q ∈ B)
    (hu : ∀ l, ringHomMemRange m i0 l ∈ B) (P : MvPolynomial m.κ AlgebraicNumbersImpl) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    mvPolynomialAlgebraicNumbers_2 m i0 P ∈ B := by
  rw [mvPolynomialAlgebraicNumbers_2, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (hc _ (hP s hs)) (prod_mem fun l _ => pow_mem (hu l) _)

theorem mvPolynomialMemSubring_4 (m : T.AlgebraicNumbersMatrixIntermediate) (cs : Finset AlgebraicNumbersImpl) (P : MvPolynomial m.κ AlgebraicNumbersImpl) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    MvPolynomial.aeval m.z P ∈ Subring.closure (algebraMap AlgebraicNumbersImpl T.R '' cs ∪ Set.range m.z) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (Subring.subset_closure
      (show algebraMap AlgebraicNumbersImpl T.R (P.coeff s) ∈ algebraMap AlgebraicNumbersImpl T.R '' (cs : Set AlgebraicNumbersImpl) ∪ Set.range m.z from Or.inl ⟨_, hP s hs, rfl⟩))
    (prod_mem fun l _ => pow_mem (Subring.subset_closure
      (show m.z l ∈ algebraMap AlgebraicNumbersImpl T.R '' (cs : Set AlgebraicNumbersImpl) ∪ Set.range m.z from Or.inr ⟨l, rfl⟩)) _)

theorem matrixInProof_682 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (hJ0Impl : m.J I ≠ 0) :
    T.matrixInProof_16 (T.k * (T.n + 1) + 1) (m.J I) := by
  have hContinuousAtDistinct_2 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply hJ0Impl
    have hj := m.jac I t ht
    rw [subgroupInProof.integralIdentity, h0, mul_zero, mul_zero] at hj
    exact IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm)
  obtain ⟨j1Impl, f1, g1, hf1, hg1, he1⟩ :=
    (T.rangeIff _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply hContinuousAtDistinct_2; rw [he1, map_zero, div_zero]
  have hMapNeZeroIffDistinct_4 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have hMulIdentity_10 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [subgroupInProof.integralIdentity, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hMapNeZeroIffDistinct_4]
  apply matrixInProof_698 hg10 hg1
  rw [hMulIdentity_10, show T.k * (T.n + 1) + 1 + j1Impl = 1 * (T.k * (T.n + 1)) + (1 + j1Impl) by ring]
  exact matrixInProof_449 (matrixInProof_602 (m.z1Impl (I 0)) _) (matrixInProof_449 T.hNeInProof_2.2 hf1)

end aInProof_16

theorem hxSucc : SubgroupSubalgebraCondition_2 := by
  intro T m n c x S hx hS
  classical
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have ht1Impl : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have hz0Impl : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hJx : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hZImpl : T.ι (m.z (I 0)) ≠ 0 := valueNeZero_625 hz0Impl
  have hAInProof_10 : T.ι (m.J I) ≠ 0 := valueNeZero_625 hJx
  have hMapZeroIdentity_2 := matrixInProof_682 m I t ht1Impl (fun h => hJx (by rw [h, map_zero]))
  have hS' : ∀ f ∈ S, ∃ (j : ℕ) (F G : T.R), F ∈ T.aevalEqU m.Γ ∧ G ∈ T.aevalEqU m.Γ ∧ T.matrixInProof_16 j F ∧ T.matrixInProof_16 j G ∧
      T.ev x G ≠ 0 ∧ T.φ f * T.ι G = T.ι F := by
    intro f hf
    obtain ⟨z, j, F, hF, G, hG, hHcoordEachIdentity, hDLeCard, hEvalNeZero, he, -⟩ := hS f hf
    exact ⟨j, F, G, hF, hG, hHcoordEachIdentity, hDLeCard, hEvalNeZero, he⟩
  choose! castGt DetIdentityAlgAlgebraicNumbersToData SubringMvPolynomialCondition hFf hGf hHcoordEachIdentity hDLeCard hEvalNeZero hfe using hS'
  have hMvPolynomialIdentity_40 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, P.IsHomogeneous (castGt f) ∧ MvPolynomial.aeval m.z P = DetIdentityAlgAlgebraicNumbersToData f :=
    fun f hf => isHomogeneousEqF m (hFf f hf) (hHcoordEachIdentity f hf)
  choose! submoduleSubmodule_2 submoduleSubmodule_19 overInProof_24 using hMvPolynomialIdentity_40
  have hMvPolynomialIdentity_60 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, P.IsHomogeneous (castGt f) ∧ MvPolynomial.aeval m.z P = SubringMvPolynomialCondition f :=
    fun f hf => isHomogeneousEqF m (hGf f hf) (hDLeCard f hf)
  choose! AddSubmonoidAevalCondition aInProof_18 hPG using hMvPolynomialIdentity_60
  have hr' : ∀ ilImpl : Fin T.n × m.κ, ∃ r, r ∈ T.aevalEqU m.Γ ∧ T.matrixInProof_16 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d ilImpl.1 (ringHomMemRange m (I 0) ilImpl.2)) * T.ι (m.J I) = T.ι r :=
    fun ilImpl => matrixIdentity_627 m I t d ht1Impl hdt x hx' ilImpl.1 ilImpl.2
  choose rr hrInProof_4 hrInProof_3 hrInProof_2 using hr'
  have hMvPolynomialAlgebraicNumbers : ∀ ilImpl : Fin T.n × m.κ, ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, P.IsHomogeneous (T.k * (T.n + 1) + 1) ∧
      MvPolynomial.aeval m.z P = rr ilImpl := fun ilImpl => isHomogeneousEqF m (hrInProof_4 ilImpl) (hrInProof_3 ilImpl)
  choose PrImpl aInProof_11 primeInProof_32 using hMvPolynomialAlgebraicNumbers
  obtain ⟨MvPolynomialMulIdentityCondition, hAInProof_20, hPJ⟩ := isHomogeneousEqF m (m.matrixMorGt I) hMapZeroIdentity_2
  obtain ⟨⟨c', hPts_4, hLtMinIdentity_5⟩, -⟩ := (m.pts (fun i => T.ev x (m.z i))).1 ⟨x, rfl⟩
  have hmonImpl : MvPolynomial.aeval m.z (MvPolynomial.monomial c' (1 : AlgebraicNumbersImpl)) = m.optionEquivLeftEqZero c' := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]; rfl
  have hMvPolynomialIdentity_93 : (MvPolynomial.monomial c' (1 : AlgebraicNumbersImpl)).IsHomogeneous m.e :=
    MvPolynomial.isHomogeneous_monomial _ (m.hDegreeEqE.2 c' hPts_4)
  have hMvPolynomialIdentity_7 : (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgebraicNumbersImpl).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hX : MvPolynomial.aeval m.z (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgebraicNumbersImpl) = m.z (I 0) :=
    MvPolynomial.aeval_X _ _
  have hAInProof_12 : T.ev x (m.optionEquivLeftEqZero c') ≠ 0 := by
    unfold subgroupInProof.AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hLtMinIdentity_5 i hi)
  have hAInProof_14 : T.ι (m.optionEquivLeftEqZero c') ≠ 0 := valueNeZero_625 hAInProof_12
  have hSumIdentity_15 : ∀ f ∈ S, T.ι (SubringMvPolynomialCondition f) ≠ 0 := fun f hf => valueNeZero_625 (hEvalNeZero f hf)
  let Ps : Finset (MvPolynomial m.κ AlgebraicNumbersImpl) := ((S.image submoduleSubmodule_2 ∪ S.image AddSubmonoidAevalCondition) ∪ Finset.univ.image PrImpl) ∪
    {MvPolynomialMulIdentityCondition, MvPolynomial.monomial c' 1, MvPolynomial.X (I 0)}
  let cs : Finset AlgebraicNumbersImpl := Ps.biUnion algebraicNumbers_19
  have hcs : ∀ P ∈ Ps, ∀ s ∈ P.support, P.coeff s ∈ cs := fun P hP s hs =>
    Finset.mem_biUnion.2 ⟨P, hP, coeffMemAlgebraicNumbers_3 P hs⟩
  have hSubmoduleSubmoduleIdentity_11 : ∀ f ∈ S, submoduleSubmodule_2 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem submoduleSubmodule_2 hf)))
  have hAInProof_7 : ∀ f ∈ S, AddSubmonoidAevalCondition f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem AddSubmonoidAevalCondition hf)))
  have hAInProof_6 : ∀ ilImpl, PrImpl ilImpl ∈ Ps := fun ilImpl =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem PrImpl (Finset.mem_univ ilImpl)))
  have hMemUnionRightIdentity_9 : MvPolynomialMulIdentityCondition ∈ Ps := Finset.mem_union_right _ (by simp)
  have hMvPolynomialEqMemUnionRight_2 : MvPolynomial.monomial c' (1 : AlgebraicNumbersImpl) ∈ Ps := Finset.mem_union_right _ (by simp)
  have hMvPolynomialEqMemUnionRight : (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgebraicNumbersImpl) ∈ Ps := Finset.mem_union_right _ (by simp)
  let u' : T.R := ∏ f ∈ S, SubringMvPolynomialCondition f
  let u : T.R := m.z (I 0) * m.J I * m.optionEquivLeftEqZero c' * u'
  let e : ℕ := 1 + (T.k * (T.n + 1) + 1) + m.e + ∑ f ∈ S, castGt f
  have hMatrixIdentity_150 : T.matrixInProof_16 m.e (m.optionEquivLeftEqZero c') := by rw [← hmonImpl]; exact matrixMvPolynomial_26 m hMvPolynomialIdentity_93
  have hdu : T.matrixInProof_16 e u :=
    matrixInProof_449 (matrixInProof_449 (matrixInProof_449 (m.z1Impl _) hMapZeroIdentity_2) hMatrixIdentity_150) (matrixMemProd S castGt SubringMvPolynomialCondition hDLeCard)
  have tendstoAtTop_26 : T.ev x u ≠ 0 := by
    simp only [u, u', map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz0Impl hJx) hAInProof_12) (Finset.prod_ne_zero_iff.2 fun f hf => hEvalNeZero f hf)
  have hSymmetric : T.ι u ≠ 0 := valueNeZero_625 tendstoAtTop_26
  have hUEqTwo : T.ι u = T.ι (m.z (I 0)) * T.ι (m.J I) * T.ι (m.optionEquivLeftEqZero c') * ∏ f ∈ S, T.ι (SubringMvPolynomialCondition f) := by
    simp only [u, u', map_mul, map_prod]
  let rangeEqTop : Set T.Ω := insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap AlgebraicNumbersImpl T.R q)) '' (cs : Set AlgebraicNumbersImpl) ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0)))
  let C : Subring T.Ω := Subring.closure rangeEqTop
  let A : Subring T.F := C.comap T.φ
  have hgr : rangeEqTop ⊆ T.φ.range := by
    intro y hy
    rcases hy with rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩
    · exact (T.rangeIff _).2 ⟨e, _, u, by have h := matrixInProof_602 (m.z1Impl (I 0)) e; rwa [one_mul] at h, hdu, by rw [map_pow]⟩
    · exact (T.rangeIff _).2 ⟨0, algebraMap AlgebraicNumbersImpl T.R q, 1, matrixAlgebraMap_13 q, matrixInProof_869, by rw [map_one, div_one]⟩
    · exact rangeMembership_33 m (I 0) i
  have hCr : C ≤ T.φ.range := (Subring.closure_le).2 hgr
  have hA : A.map T.φ = C := by rw [Subring.map_comap_eq, inf_eq_left.2 hCr]
  have isCoprimeAlgebraMap_2 : ∀ a, a ∈ A ↔ T.φ a ∈ C := fun a => Iff.rfl
  have hCNotMemAdjoin : ∀ q ∈ cs, algebraicNumbers_6 T q ∈ A := fun q hq => by
    rw [isCoprimeAlgebraMap_2, algebraicNumbersEqAlgebraMap_3]; exact Subring.subset_closure (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  have hMem_23 : ∀ l, ringHomMemRange m (I 0) l ∈ A := fun l => by
    rw [isCoprimeAlgebraMap_2, ringHomMemRangeEq]; exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
  have hfac : ∀ P ∈ Ps, ∀ {j : ℕ} {g : T.R}, P.IsHomogeneous j → MvPolynomial.aeval m.z P = g →
      T.ι g / T.ι (m.z (I 0)) ^ j ∈ C := by
    intro P hP j g hh hg
    rw [← hg, ← mvPolynomialIdentity_264 m (I 0) hZImpl hh]
    exact bMembership_14 m (I 0) cs A hCNotMemAdjoin hMem_23 P (hcs P hP)
  have hVC : T.ι (m.z (I 0)) ^ e / T.ι u ∈ C := Subring.subset_closure (Set.mem_insert _ _)
  have hSubsetIdentity : T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1 ∈ C := hfac _ hMvPolynomialEqMemUnionRight hMvPolynomialIdentity_7 hX
  have hJInvIdentity : T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := hfac _ hMemUnionRightIdentity_9 hAInProof_20 hPJ
  have hMf : T.ι (m.optionEquivLeftEqZero c') / T.ι (m.z (I 0)) ^ m.e ∈ C := hfac _ hMvPolynomialEqMemUnionRight_2 hMvPolynomialIdentity_93 hmonImpl
  have hCastGtIdentity_3 : ∀ f ∈ S, T.ι (SubringMvPolynomialCondition f) / T.ι (m.z (I 0)) ^ (castGt f) ∈ C := fun f hf =>
    hfac _ (hAInProof_7 f hf) (aInProof_18 f hf) (hPG f hf)
  have hCastGtIdentity_4 : ∀ f ∈ S, T.ι (DetIdentityAlgAlgebraicNumbersToData f) / T.ι (m.z (I 0)) ^ (castGt f) ∈ C := fun f hf =>
    hfac _ (hSubmoduleSubmoduleIdentity_11 f hf) (submoduleSubmodule_19 f hf) (overInProof_24 f hf)
  have hFinrankEqIsIntegralClosure : ∀ ilImpl, T.ι (rr ilImpl) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := fun ilImpl =>
    hfac _ (hAInProof_6 ilImpl) (aInProof_11 ilImpl) (primeInProof_32 ilImpl)

  have hSA : ∀ f ∈ S, f ∈ A := by
    intro f hf
    rw [isCoprimeAlgebraMap_2]
    have hValueNeZero_30 : T.φ f = T.ι (DetIdentityAlgAlgebraicNumbersToData f) / T.ι (SubringMvPolynomialCondition f) := by rw [eq_div_iff (hSumIdentity_15 f hf), hfe f hf]
    have hprodImpl : ∏ f' ∈ S.erase f, (T.ι (SubringMvPolynomialCondition f') / T.ι (m.z (I 0)) ^ castGt f') ∈ C :=
      prod_mem fun f' hf' => hCastGtIdentity_3 f' (Finset.mem_of_mem_erase hf')
    have hQ : ∏ f' ∈ S.erase f, T.ι (SubringMvPolynomialCondition f') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' hf' => hSumIdentity_15 f' (Finset.mem_of_mem_erase hf')
    have key : T.φ f = (T.ι (DetIdentityAlgAlgebraicNumbersToData f) / T.ι (m.z (I 0)) ^ castGt f) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) *
          (T.ι (m.optionEquivLeftEqZero c') / T.ι (m.z (I 0)) ^ m.e) * ∏ f' ∈ S.erase f, (T.ι (SubringMvPolynomialCondition f') / T.ι (m.z (I 0)) ^ castGt f')) := by
      rw [hValueNeZero_30, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hUEqTwo, ← Finset.mul_prod_erase S _ hf]
      have he_eq : e = 1 + (T.k * (T.n + 1) + 1) + m.e + (castGt f + ∑ f' ∈ S.erase f, castGt f') := by
        simp only [e]; rw [Finset.add_sum_erase S castGt hf]
      rw [he_eq]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (hCastGtIdentity_4 f hf) hVC) (mul_mem (mul_mem (mul_mem hSubsetIdentity hJInvIdentity) hMf) hprodImpl)
  have hRingHomIdentity_9 : ∏ f ∈ S, (T.ι (SubringMvPolynomialCondition f) / T.ι (m.z (I 0)) ^ castGt f) ∈ C := prod_mem fun f hf => hCastGtIdentity_3 f hf
  have hByIdentity_112 : ∏ f ∈ S, T.ι (SubringMvPolynomialCondition f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => hSumIdentity_15 f hf
  have hPderiv_2 : ∀ i l, d i (ringHomMemRange m (I 0) l) ∈ A := by
    intro i l
    rw [isCoprimeAlgebraMap_2]
    have hHasDerivAtEqDifferentiableAt : T.φ (d i (ringHomMemRange m (I 0) l)) = T.ι (rr (i, l)) / T.ι (m.J I) := by
      rw [eq_div_iff hAInProof_10]; exact hrInProof_2 (i, l)
    have key : T.φ (d i (ringHomMemRange m (I 0) l)) =
        (T.ι (rr (i, l)) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.optionEquivLeftEqZero c') / T.ι (m.z (I 0)) ^ m.e) *
          ∏ f ∈ S, (T.ι (SubringMvPolynomialCondition f) / T.ι (m.z (I 0)) ^ castGt f)) := by
      rw [hHasDerivAtEqDifferentiableAt, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hUEqTwo]
      simp only [e]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (hFinrankEqIsIntegralClosure (i, l)) hVC) (mul_mem (mul_mem hSubsetIdentity hMf) hRingHomIdentity_9)
  obtain ⟨V, hV⟩ := RingHom.mem_range.1 (hgr (Set.mem_insert _ _))
  have hAlgebraMapMemA : V ∈ A := by rw [isCoprimeAlgebraMap_2, hV]; exact hVC
  have hMvPolynomialMonomial : T.φ (mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.X (I 0)) * mvPolynomialAlgebraicNumbers_2 m (I 0) MvPolynomialMulIdentityCondition * mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, mvPolynomialAlgebraicNumbers_2 m (I 0) (AddSubmonoidAevalCondition f)) = T.ι u / T.ι (m.z (I 0)) ^ e := by
    have hProdEqCastGt : ∏ f ∈ S, T.φ (mvPolynomialAlgebraicNumbers_2 m (I 0) (AddSubmonoidAevalCondition f)) = ∏ f ∈ S, (T.ι (SubringMvPolynomialCondition f) / T.ι (m.z (I 0)) ^ castGt f) :=
      Finset.prod_congr rfl fun f hf => by rw [mvPolynomialIdentity_264 m (I 0) hZImpl (aInProof_18 f hf), hPG f hf]
    rw [map_mul, map_mul, map_mul, map_prod, hProdEqCastGt, mvPolynomialIdentity_264 m (I 0) hZImpl hMvPolynomialIdentity_7, mvPolynomialIdentity_264 m (I 0) hZImpl hAInProof_20,
      mvPolynomialIdentity_264 m (I 0) hZImpl hMvPolynomialIdentity_93, hX, hPJ, hmonImpl, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hUEqTwo]
    simp only [e]
    field_simp
    ring
  let B : Subring T.F :=
    { carrier := {a | a ∈ A ∧ ∀ i, d i a ∈ A}
      zero_mem' := ⟨A.zero_mem, fun i => by rw [map_zero]; exact A.zero_mem⟩
      one_mem' := ⟨A.one_mem, fun i => by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨ha1Impl, ha2Impl⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.add_mem ha1Impl hb1, fun i => by rw [map_add]; exact A.add_mem (ha2Impl i) (hb2 i)⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨ha1Impl, ha2Impl⟩ := ha
        exact ⟨A.neg_mem ha1Impl, fun i => by rw [map_neg]; exact A.neg_mem (ha2Impl i)⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨ha1Impl, ha2Impl⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.mul_mem ha1Impl hb1, fun i => by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact A.add_mem (A.mul_mem ha1Impl (hb2 i)) (A.mul_mem hb1 (ha2Impl i))⟩ }
  have hBmem : ∀ a, a ∈ B ↔ a ∈ A ∧ ∀ i, d i a ∈ A := fun a => Iff.rfl
  have hCBound_2 : ∀ q ∈ cs, algebraicNumbers_6 T q ∈ B := fun q hq =>
    (hBmem _).2 ⟨hCNotMemAdjoin q hq, fun i => by rw [valueEqZero_762]; exact A.zero_mem⟩
  have huB : ∀ l, ringHomMemRange m (I 0) l ∈ B := fun l => (hBmem _).2 ⟨hMem_23 l, fun i => hPderiv_2 i l⟩
  have hAlgebraMapIdentity_18 : ∀ P ∈ Ps, mvPolynomialAlgebraicNumbers_2 m (I 0) P ∈ B := fun P hP => bMembership_14 m (I 0) cs B hCBound_2 huB P (hcs P hP)
  have hPolynomialIdentity_2 : mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.X (I 0)) * mvPolynomialAlgebraicNumbers_2 m (I 0) MvPolynomialMulIdentityCondition * mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, mvPolynomialAlgebraicNumbers_2 m (I 0) (AddSubmonoidAevalCondition f) ∈ B :=
    mul_mem (mul_mem (mul_mem (hAlgebraMapIdentity_18 _ hMvPolynomialEqMemUnionRight) (hAlgebraMapIdentity_18 _ hMemUnionRightIdentity_9)) (hAlgebraMapIdentity_18 _ hMvPolynomialEqMemUnionRight_2)) (prod_mem fun f hf => hAlgebraMapIdentity_18 _ (hAInProof_7 f hf))
  have hVU : V * (mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.X (I 0)) * mvPolynomialAlgebraicNumbers_2 m (I 0) MvPolynomialMulIdentityCondition * mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, mvPolynomialAlgebraicNumbers_2 m (I 0) (AddSubmonoidAevalCondition f)) = 1 := T.φ.injective (by
    rw [map_mul, hV, hMvPolynomialMonomial, map_one]
    field_simp)
  have hVBImpl : V ∈ B := by
    refine (hBmem _).2 ⟨hAlgebraMapMemA, fun i => ?_⟩
    have h := congrArg (d i) hVU
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h2 : d i V = -(V * V) * d i (mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.X (I 0)) * mvPolynomialAlgebraicNumbers_2 m (I 0) MvPolynomialMulIdentityCondition *
        mvPolynomialAlgebraicNumbers_2 m (I 0) (MvPolynomial.monomial c' 1) * ∏ f ∈ S, mvPolynomialAlgebraicNumbers_2 m (I 0) (AddSubmonoidAevalCondition f)) := by
      linear_combination V * h - (d i V) * hVU
    rw [h2]
    exact A.mul_mem (A.neg_mem (A.mul_mem hAlgebraMapMemA hAlgebraMapMemA)) (((hBmem _).1 hPolynomialIdentity_2).2 i)
  have hgB : rangeEqTop ⊆ (B.map T.φ : Set T.Ω) := by
    intro y hy
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨l, rfl⟩
    · exact Subring.mem_map.2 ⟨V, hVBImpl, hV⟩
    · exact Subring.mem_map.2 ⟨algebraicNumbers_6 T q, hCBound_2 q hq, algebraicNumbersEqAlgebraMap_3 q⟩
    · exact Subring.mem_map.2 ⟨ringHomMemRange m (I 0) l, huB l, ringHomMemRangeEq m (I 0) l⟩
  have hAB : ∀ a ∈ A, a ∈ B := by
    intro a ha
    have h1 : T.φ a ∈ B.map T.φ := (Subring.closure_le.2 hgB) ((isCoprimeAlgebraMap_2 a).1 ha)
    obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective hba]
  refine ⟨⟨⟨I, rfl, t, d, ht⟩, e, u, cs, A, ⟨hdu, c', hPts_4, u', rfl, ?_⟩, hA,
    fun i a ha => ((hBmem a).1 (hAB a ha)).2 i⟩, rfl, tendstoAtTop_26, hSA⟩
  intro y hy
  rcases hy with rfl | rfl
  · show ∏ f ∈ S, SubringMvPolynomialCondition f ∈ Subring.closure _
    exact prod_mem fun f hf => by rw [← hPG f hf]; exact mvPolynomialMemSubring_4 m cs (AddSubmonoidAevalCondition f) (hcs _ (hAInProof_7 f hf))
  · rw [← hPJ]; exact mvPolynomialMemSubring_4 m cs MvPolynomialMulIdentityCondition (hcs _ hMemUnionRightIdentity_9)

end PureShimura.IntegralLieConnections
