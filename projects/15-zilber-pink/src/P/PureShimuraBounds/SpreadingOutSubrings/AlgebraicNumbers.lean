import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections

open GradedRingModels (subgroupInProof AlgebraicNumbersImpl MvPolynomialIsHomogeneousCondition)

section aInProof_8
variable {T : subgroupInProof}

theorem matrixIffPow {j : ℕ} {f : T.R} : T.matrixInProof_16 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem matrixInProof_892 (j : ℕ) : T.matrixInProof_16 j 0 := matrixIffPow.2 fun s x => by simp

theorem matrixInProof_467 : T.matrixInProof_16 0 1 := matrixIffPow.2 fun s x => by simp

theorem matrixAlgebraMap_7 (q : AlgebraicNumbersImpl) : T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R q) := matrixIffPow.2 fun s x => by simp

theorem matrixInProof_589 {i j : ℕ} {f g : T.R} (hf : T.matrixInProof_16 i f) (hg : T.matrixInProof_16 j g) : T.matrixInProof_16 (i + j) (f * g) :=
  matrixIffPow.2 fun s x => by rw [map_mul, map_mul, matrixIffPow.1 hf s x, matrixIffPow.1 hg s x, pow_add]; ring

theorem matrixInProof_804 {j : ℕ} {f g : T.R} (hf : T.matrixInProof_16 j f) (hg : T.matrixInProof_16 j g) : T.matrixInProof_16 j (f + g) :=
  matrixIffPow.2 fun s x => by rw [map_add, map_add, matrixIffPow.1 hf s x, matrixIffPow.1 hg s x]; ring

theorem matrixInProof_716 {j : ℕ} {f : T.R} (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (-f) :=
  matrixIffPow.2 fun s x => by rw [map_neg, map_neg, matrixIffPow.1 hf s x]; ring

theorem matrixInProof_543 {j : ℕ} {f : T.R} (hf : T.matrixInProof_16 j f) (n : ℕ) : T.matrixInProof_16 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (matrixInProof_467 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact matrixInProof_589 ih hf

theorem fEqZero_40 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgebraicNumbersImpl id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgebraicNumbersImpl).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem aIdentity_123 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem fIdentity_29 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.matrixInProof_16 j f) (hg : ∀ i, T.matrixInProof_16 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply aIdentity_123 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := matrixIffPow.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [matrixIffPow.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => fEqZero_40 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply fEqZero_40; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply fEqZero_40; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem matrixInProof_936 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.matrixInProof_16 j g) (hagImpl : T.matrixInProof_16 (l + j) (a * g)) : T.matrixInProof_16 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.grImpl a
  have hzeroImpl : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi hilImpl
    have hm : c i * g = 0 := by
      apply fEqZero_40; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (aIdentity_123 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg hilImpl, zero_mul]
        · intro s hs
          have e1 := matrixIffPow.1 hagImpl (Units.mk0 s hs) x
          have e2 := matrixIffPow.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have e3Impl : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [matrixIffPow.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := e3Impl
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi hilImpl => hzeroImpl i hi hilImpl)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => hzeroImpl i hi (fun h => hl (h ▸ hi)))]
    exact matrixInProof_892 l

theorem mulMembership_27 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aevalEqU A) (hg : g ∈ T.aevalEqU A) : f * g ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem addMembership_44 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aevalEqU A) (hg : g ∈ T.aevalEqU A) : f + g ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem mapNegSubgroupMem_2 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aevalEqU A) : -f ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem mapOneSubgroupMem {A : Subgroup T.G} : (1 : T.R) ∈ T.aevalEqU A := fun γ _ => map_one _
theorem mapZeroSubgroupMem_2 {A : Subgroup T.G} : (0 : T.R) ∈ T.aevalEqU A := fun γ _ => map_zero _
theorem powMembership_23 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aevalEqU A) (n : ℕ) : f ^ n ∈ T.aevalEqU A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem fMemBot_2 (f : T.R) : f ∈ T.aevalEqU ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem cIdentity_3 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem valInProof_12 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hdfImpl_2, hMaxEqBy_3, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, addMembership_44 (mulMembership_27 hf hg') (mulMembership_27 hf' hg), g * g', mulMembership_27 hg hg',
    matrixInProof_804 (matrixInProof_589 hdfImpl hMaxEqBy_3) (by rw [add_comm]; exact matrixInProof_589 hdfImpl_2 torsionPoints), matrixInProof_589 torsionPoints hMaxEqBy_3,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem valInProof_10 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hdfImpl_2, hMaxEqBy_3, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', mulMembership_27 hf hf', g * g', mulMembership_27 hg hg', matrixInProof_589 hdfImpl hdfImpl_2, matrixInProof_589 torsionPoints hMaxEqBy_3,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem valInProof_27 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  refine ⟨j, -f, mapNegSubgroupMem_2 hf, g, hg, matrixInProof_716 hdfImpl, torsionPoints, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem valInProof_13 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, mapZeroSubgroupMem_2, 1, mapOneSubgroupMem, matrixInProof_892 0, matrixInProof_467, by simp, by simp, by simp⟩

theorem valInProof_17 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, mapOneSubgroupMem, 1, mapOneSubgroupMem, matrixInProof_467, matrixInProof_467, by simp, by simp, by simp⟩

theorem valInProof_14 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have rEqZero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply rEqZero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, torsionPoints, hdfImpl, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end aInProof_8

def subringInProof_95 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valInProof_10 h h'⟩
  one_mem' := ⟨1, valInProof_17⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valInProof_12 h h'⟩
  zero_mem' := ⟨0, valInProof_13⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, valInProof_27 h⟩

theorem subringIffVal {T : subgroupInProof} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ subringInProof_95 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def subringInProof_164 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : subringInProof_95 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := cIdentity_3 (Classical.choose_spec (subringInProof_95 T A x).one_mem) valInProof_17
  map_mul' a b := cIdentity_3 (Classical.choose_spec (a * b).2) (valInProof_10 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := cIdentity_3 (Classical.choose_spec (subringInProof_95 T A x).zero_mem) valInProof_13
  map_add' a b := cIdentity_3 (Classical.choose_spec (a + b).2) (valInProof_12 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem valSubring {T : subgroupInProof} {A : Subgroup T.G} {x : T.X} (a : subringInProof_95 T A x) : Val A x a.1 (subringInProof_164 T A x a) :=
  Classical.choose_spec a.2

theorem lMembership_10 (T : subgroupInProof) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨subringInProof_95 T A x, subringInProof_164 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, cIdentity_3 (valSubring ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact valSubring ⟨a, ha⟩
  · intro a ha; exact ⟨_, valInProof_14 (valSubring a) ha⟩

def ringHomMemRange_2 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem ringHomMemRangeEq_6 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomMemRange_2 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def toFunMapOne_22 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := ringHomMemRange_2 T Ψ h
  map_one' := T.φ.injective (by rw [ringHomMemRangeEq_6, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [ringHomMemRangeEq_6, map_mul, map_mul, ringHomMemRangeEq_6, ringHomMemRangeEq_6])
  map_zero' := T.φ.injective (by rw [ringHomMemRangeEq_6, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [ringHomMemRangeEq_6, map_add, map_add, ringHomMemRangeEq_6, ringHomMemRangeEq_6])

theorem subringEq_2 {S : Type} [Ring S] (T : subgroupInProof) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (toFunMapOne_22 T Ψ h s) = Ψ s := ringHomMemRangeEq_6 T Ψ h s

section aInProof_13
variable {T : subgroupInProof}

def toRingEquivInProof_2 (T : subgroupInProof) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem isFractionRingRingEquivOfRingEquivEq_4 (g : T.G) (r : T.R) : toRingEquivInProof_2 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rIdentity_26 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem yIdentity_78 (g : T.G) (y : T.Ω) : toRingEquivInProof_2 T g (toRingEquivInProof_2 T g⁻¹ y) = y := by
  have : ((toRingEquivInProof_2 T g).toRingHom.comp (toRingEquivInProof_2 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [isFractionRingRingEquivOfRingEquivEq_4, isFractionRingRingEquivOfRingEquivEq_4, rIdentity_26]
  exact congrArg (fun ψ => ψ y) this

theorem smulInvSmulEq (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.algebraicNumbersIdentity g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem matrixInProof_762 {j : ℕ} {f : T.R} (g : T.G) (hf : T.matrixInProof_16 j f) : T.matrixInProof_16 j (T.ρ g f) :=
  matrixIffPow.2 fun s x => by rw [smulInvSmulEq, smulInvSmulEq, T.mvPolynomialNeAeval, matrixIffPow.1 hf]

theorem rangeMembership_42 (g : T.G) (a : T.F) : toRingEquivInProof_2 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.rangeIff (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.rangeIff _).2 ⟨j, T.ρ g f, T.ρ g h, matrixInProof_762 g hf, matrixInProof_762 g hh, ?_⟩
  rw [ha, map_div₀, isFractionRingRingEquivOfRingEquivEq_4, isFractionRingRingEquivOfRingEquivEq_4]

def toRingHomRangeMembership_2 (T : subgroupInProof) (g : T.G) : T.F →+* T.F :=
  toFunMapOne_22 T ((toRingEquivInProof_2 T g).toRingHom.comp T.φ) (fun a => rangeMembership_42 g a)

theorem subringEqEq_2 (g : T.G) (a : T.F) : T.φ (toRingHomRangeMembership_2 T g a) = toRingEquivInProof_2 T g (T.φ a) :=
  subringEq_2 T _ _ a

theorem valIff (T : subgroupInProof) : ∀ g : T.G, ∃ π, PbImpl g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨toRingHomRangeMembership_2 T g⁻¹, fun a => subringEqEq_2 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, hdfImpl, hDenLeH, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, fMemBot_2 _, T.ρ g h, fMemBot_2 _, matrixInProof_762 g hdfImpl, matrixInProof_762 g hDenLeH,
      by rwa [T.algebraicNumbersIdentity], ?_, by rw [T.algebraicNumbersIdentity, T.algebraicNumbersIdentity]; exact hc⟩
    rw [subringEqEq_2] at ha
    have := congrArg (toRingEquivInProof_2 T g) ha
    rwa [map_mul, yIdentity_78, isFractionRingRingEquivOfRingEquivEq_4, isFractionRingRingEquivOfRingEquivEq_4] at this
  · rintro ⟨j, f, -, h, -, hdfImpl, hDenLeH, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, fMemBot_2 _, T.ρ g⁻¹ h, fMemBot_2 _, matrixInProof_762 g⁻¹ hdfImpl, matrixInProof_762 g⁻¹ hDenLeH,
      by rwa [smulInvSmulEq, inv_inv], ?_, by rw [smulInvSmulEq, smulInvSmulEq, inv_inv]; exact hc⟩
    rw [subringEqEq_2, ← isFractionRingRingEquivOfRingEquivEq_4, ← isFractionRingRingEquivOfRingEquivEq_4, ← map_mul, ha]

theorem valueNeZero_333 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem rangeMembership_48 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.rangeIff _).2 ⟨1, m.z l, m.z i0, m.z1Impl l, m.z1Impl i0, rfl⟩

def ringHomMemRange_4 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (rangeMembership_48 m i0 l))

theorem ringHomMemRangeEq_2 (m : T.AlgebraicNumbersMatrixIntermediate) (i0 l : m.κ) : T.φ (ringHomMemRange_4 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (rangeMembership_48 m i0 l))

theorem sumIdentity_491 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem reprIdentity_39 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sumIdentity_491]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sumIdentity_617 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, reprIdentity_39 (d i) (t b)]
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
        rw [reprIdentity_39 D (t j), reprIdentity_39 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (reprIdentity_39 D a).symm

theorem existsSubalgebra_14 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) : ∃ c : subalgebraInProof_5 m T.n, c.subalgebraInProof x := by
  obtain ⟨I, hI, -⟩ := m.imm x
  let t : Fin T.n → T.F := fun b => ringHomMemRange_4 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => ringHomMemRangeEq_2 m (I 0) (I b.succ))
    rw [subgroupInProof.integralIdentity, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨ringHomMemRangeEq_2 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sumIdentity_491]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem valueEqZero_185 {K : Type} [Field K] (ψ : AlgebraicNumbersImpl →+* K) (D : Derivation ℤ K K) (q : AlgebraicNumbersImpl) : D (ψ q) = 0 := by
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

theorem fullSubsetAdjoinEq_3 (m : T.AlgebraicNumbersMatrixIntermediate) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem injectiveMapDivEq_6 (m : T.AlgebraicNumbersMatrixIntermediate) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : toRingHomRangeMembership_2 T γ (ringHomMemRange_4 m i0 l) = ringHomMemRange_4 m i0 l :=
  T.φ.injective (by rw [subringEqEq_2, ringHomMemRangeEq_2, map_div₀, isFractionRingRingEquivOfRingEquivEq_4, isFractionRingRingEquivOfRingEquivEq_4, fullSubsetAdjoinEq_3 m hγ, fullSubsetAdjoinEq_3 m hγ])

theorem aIdentity_169 (γ : T.G) (a : T.F) : toRingHomRangeMembership_2 T γ (toRingHomRangeMembership_2 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [subringEqEq_2, subringEqEq_2, yIdentity_78])

theorem injectiveMapDivEq_2 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : toRingHomRangeMembership_2 T γ⁻¹ a = a) : toRingHomRangeMembership_2 T γ (d i a) = d i a := by
  have hInjectiveIdentity_17 : ∀ b, toRingHomRangeMembership_2 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [subringEqEq_2, ht, map_div₀, isFractionRingRingEquivOfRingEquivEq_4, isFractionRingRingEquivOfRingEquivEq_4, fullSubsetAdjoinEq_3 m (inv_mem hγ), fullSubsetAdjoinEq_3 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => toRingHomRangeMembership_2 T γ (d i (toRingHomRangeMembership_2 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show toRingHomRangeMembership_2 T γ (d i (toRingHomRangeMembership_2 T γ⁻¹ (a * b))) = a • toRingHomRangeMembership_2 T γ (d i (toRingHomRangeMembership_2 T γ⁻¹ b)) + b • toRingHomRangeMembership_2 T γ (d i (toRingHomRangeMembership_2 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aIdentity_169, aIdentity_169,
        smul_eq_mul, smul_eq_mul])
  have hRatFunc : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show toRingHomRangeMembership_2 T γ (d i (toRingHomRangeMembership_2 T γ⁻¹ (t b))) = _
    rw [hInjectiveIdentity_17, hdt]
    split_ifs <;> simp
  have h := sumIdentity_617 rfl t d hdt D' a
  simp only [hRatFunc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = toRingHomRangeMembership_2 T γ (d i a) := by show toRingHomRangeMembership_2 T γ (d i (toRingHomRangeMembership_2 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem subringMembership_105 (m : T.AlgebraicNumbersMatrixIntermediate) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (ringHomMemRange_4 m (I 0) l) ∈ subringInProof_95 T m.Γ x := by
  set u := ringHomMemRange_4 m (I 0) l with hu
  have hJImpl : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have hexpImpl : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sumIdentity_617 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have hUpdateIdentity : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact ringHomMemRangeEq_2 m (I 0) l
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
    rw [← isFractionRingRingEquivOfRingEquivEq_4, hr0, map_mul, isFractionRingRingEquivOfRingEquivEq_4, m.matrixMorGt I γ hγ, ← subringEqEq_2,
      injectiveMapDivEq_2 m I t d ht hdt hγ i u (injectiveMapDivEq_6 m (inv_mem hγ) (I 0) l)]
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
    apply matrixInProof_936 hg10 hg1
    rw [hMulIdentity_10, show T.k * (T.n + 1) + 1 + j1Impl = 1 * (T.k * (T.n + 1)) + (1 + j1Impl) by ring]
    exact matrixInProof_589 (matrixInProof_543 (m.z1Impl (I 0)) _) (matrixInProof_589 T.hNeInProof_2.2 hf1)
  have hMatrixEqBy_13 : T.matrixInProof_16 (T.k * (T.n + 1) + 1) tendstoGtAtTop := by
    obtain ⟨j2Impl, f2, g2, hf2, hg2, he2Impl⟩ := (T.rangeIff _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases hPowIdentity_37 : g2 = 0
    · have h0 : tendstoGtAtTop = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, he2Impl, hPowIdentity_37, map_zero, div_zero, mul_zero]
      rw [h0]; exact matrixInProof_892 _
    · apply matrixInProof_936 hPowIdentity_37 hg2
      have h1 : tendstoGtAtTop * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, he2Impl, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hPowIdentity_37)]
      rw [h1]; exact matrixInProof_589 hMapZeroIdentity_2 hf2
  exact ⟨T.ev x tendstoGtAtTop / T.ev x (m.J I), T.k * (T.n + 1) + 1, tendstoGtAtTop, hByIdentity_136, m.J I, m.matrixMorGt I, hMatrixEqBy_13, hMapZeroIdentity_2, hJImpl,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ hJImpl⟩

theorem mvPolynomialIdentity_375 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem mvPolynomialIdentity_233 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) (Q : MvPolynomial m.κ AlgebraicNumbersImpl) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem matrixMvPolynomial_14 (m : T.AlgebraicNumbersMatrixIntermediate) {Q : MvPolynomial m.κ AlgebraicNumbersImpl} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.matrixInProof_16 i (MvPolynomial.aeval m.z Q) := matrixIffPow.2 fun s x => by
  rw [mvPolynomialIdentity_233, mvPolynomialIdentity_233]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [matrixIffPow.1 (m.z1Impl l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvPolynomialIdentity_375 _ _ _ hQ]

def algebraicNumbers_7 (T : subgroupInProof) : AlgebraicNumbersImpl →+* T.F :=
  toFunMapOne_22 T (T.ι.comp (algebraMap AlgebraicNumbersImpl T.R)) (fun q => (T.rangeIff _).2 ⟨0, algebraMap AlgebraicNumbersImpl T.R q, 1, matrixAlgebraMap_7 q, matrixInProof_467,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem algebraicNumbersEqAlgebraMap_2 (q : AlgebraicNumbersImpl) : T.φ (algebraicNumbers_7 T q) = T.ι (algebraMap AlgebraicNumbersImpl T.R q) := subringEq_2 T _ _ q

theorem existsVal_3 (m : T.AlgebraicNumbersMatrixIntermediate) {n : ℕ} (c : subalgebraInProof_5 m n) (x : T.X) (hx : c.subalgebraInProof x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have ht1Impl : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have hz0Impl : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hAInProof_9 : T.ι (m.z (I 0)) ≠ 0 := valueNeZero_333 hz0Impl
  have eqLocusFieldRingHomEq : ∀ l, m.z l ∈ T.aevalEqU m.Γ := fun l γ hγ => fullSubsetAdjoinEq_3 m hγ l
  have hu : ∀ l, ringHomMemRange_4 m (I 0) l ∈ subringInProof_95 T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, eqLocusFieldRingHomEq l, m.z (I 0), eqLocusFieldRingHomEq _, m.z1Impl l, m.z1Impl _, hz0Impl,
      by rw [ringHomMemRangeEq_2, div_mul_cancel₀ _ hAInProof_9], div_mul_cancel₀ _ hz0Impl⟩
  have hcmImpl : ∀ q, algebraicNumbers_7 T q ∈ subringInProof_95 T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap AlgebraicNumbersImpl T.R q), 0, algebraMap AlgebraicNumbersImpl T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, mapOneSubgroupMem,
      matrixAlgebraMap_7 q, matrixInProof_467, by simp, by rw [algebraicNumbersEqAlgebraMap_2, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) P ∈ subringInProof_95 T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) P) ∈ subringInProof_95 T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, valueEqZero_185 (algebraicNumbers_7 T) (d i) q]
      exact ⟨hcmImpl q, (subringInProof_95 T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(subringInProof_95 T m.Γ x).add_mem hp.1 hq.1, (subringInProof_95 T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(subringInProof_95 T m.Γ x).mul_mem hp.1 (hu l), (subringInProof_95 T m.Γ x).add_mem
        ((subringInProof_95 T m.Γ x).mul_mem hp.1 (subringMembership_105 m I t d ht1Impl hdt x hx' i l)) ((subringInProof_95 T m.Γ x).mul_mem (hu l) hp.2)⟩
  have hEvalDistinctEqDeg : ∀ {j : ℕ} {f : T.R}, f ∈ T.aevalEqU m.Γ → T.matrixInProof_16 j f → ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl,
      T.φ (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf hdfImpl
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := fIdentity_29 hdfImpl (fun i => matrixMvPolynomial_14 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have hFEqMvPolynomial : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (algebraicNumbers_7 T) = T.ι.comp (algebraMap AlgebraicNumbersImpl T.R) := RingHom.ext fun q => algebraicNumbersEqAlgebraMap_2 q
    have hu' : (T.φ ∘ fun l => ringHomMemRange_4 m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, ringHomMemRangeEq_2, div_eq_inv_mul]
    rw [hFEqMvPolynomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      mvPolynomialIdentity_375 _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ hAInProof_9)]
  obtain ⟨j, f, hf, g, hg, hdfImpl, torsionPoints, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := hEvalDistinctEqDeg hf hdfImpl
  obtain ⟨Q, hQ⟩ := hEvalDistinctEqDeg hg torsionPoints
  have hPowNeMapPow : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hz0Impl
  have hValGt : Val m.Γ x (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, powMembership_23 (eqLocusFieldRingHomEq _) j, torsionPoints, by have h := matrixInProof_543 (m.z1Impl (I 0)) j; rwa [one_mul] at h, hPowNeMapPow,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ hPowNeMapPow⟩
  have hQne : MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) Q ≠ 0 := by
    intro h0; apply valueNeZero_333 hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) Q)⁻¹ ∈ subringInProof_95 T m.Γ x :=
    ⟨_, valInProof_14 hValGt (div_ne_zero hgx hPowNeMapPow)⟩
  have ha_mem : a ∈ subringInProof_95 T m.Γ x := ⟨z, j, f, hf, g, hg, hdfImpl, torsionPoints, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) Q =
      MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j hAInProof_9)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (algebraicNumbers_7 T) (fun l => ringHomMemRange_4 m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ hQne]
    linear_combination h
  show d i a ∈ subringInProof_95 T m.Γ x
  rw [hda]
  exact (subringInProof_95 T m.Γ x).mul_mem ((subringInProof_95 T m.Γ x).sub_mem (hψ P).2 ((subringInProof_95 T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end aInProof_13

theorem fullCondition_2 : FiniteDimensionalFinrankCondition_2 := by
  intro T
  refine ⟨lMembership_10 T, valIff T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => existsVal_3 m c x hx i a z ha⟩⟩⟩
  · subst hn; exact existsSubalgebra_14 m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact sumIdentity_617 rfl t d (fun i b => (ht b).2 i) D a

end PureShimura.IntegralLieConnections
