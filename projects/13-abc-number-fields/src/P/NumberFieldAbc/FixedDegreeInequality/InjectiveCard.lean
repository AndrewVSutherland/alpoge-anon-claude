import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

namespace PrimeCharPCondition_62

private theorem wittVectorEqCoeff_32 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem wittVectorEqCoeff_27 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem coeffEqWittVector_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with hZImpl
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, hZImpl, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [wittVectorEqCoeff_27, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      add_zero,
      wittVectorEqCoeff_27, wittVectorEqCoeff_27]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, wittVectorEqCoeff_32]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [wittVectorEqCoeff_32]; simp only [hn, ↓reduceIte]

section supportedInProof_5
variable {V K : Type} [Field K]

private theorem coeffEqZero_58 {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (hvImpl : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact hvImpl (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))

private theorem coeffIdentity_133 {s : Set V} {v : V} (hvImpl : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have htermImpl : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply coeffEqZero_58 hQ hvImpl
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl htermImpl, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]

end supportedInProof_5

section supportedInProof_6
variable {V K : Type} [Field K]

private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)

private theorem coeffEqLead {s : Set V} {v : V} (hvImpl : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (supportedInProof : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, coeffIdentity_133 hvImpl supportedInProof (hf b hb _) (hk b hb) hb']

private theorem supportedMembership_5 (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    exact supported_mono (fun w (hw : key w < key u) => lt_trans hw hu) (hσ u)
  exact this ⟨P, hP, rfl⟩

end supportedInProof_6

section Induction
variable {V K : Type} [Field K]

private theorem finsuppIdentity_39 (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem fEqZero_25 (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases rEqZero : f = 0
    · exact rEqZero
    obtain ⟨b, hb0Impl⟩ := ne_zero_iff.mp rEqZero
    have hAlgebraMapNeMapNeZero : b ∈ f.support := mem_support_iff.mpr hb0Impl
    exact base f τ (by simpa using hf) (by have := (hb b hAlgebraMapNeMapNeZero).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono (fun w (hw : key w < N + (n + 1)) => ?_) hf) hb hσ
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, hvImpl⟩ := hex
    by_contra rEqZero
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, hvImpl]
    set k := f.support.sup (fun b => b v) with hLogHeight_12
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have hEqInProof_36 : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ hPowBound_95 => by
      have := hG σ hPowBound_95 v
      rwa [hvImpl] at this
    have hmonImpl : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans hvImpl.symm))
      change key u < N + n
      omega
    have hSupportedIdentity : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ hPowBound_95 P hP =>
      supportedMembership_5 key σ (hG σ hPowBound_95) (N + n) hP
    have hLeadIdentity : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => hmonImpl b (Finset.mem_filter.mp hb).1 _
    have hidImpl : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := coeffEqLead (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => hmonImpl b hb c) hk hb'
      simpa using this
    have hzeroImpl : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (coeffEqZero_58 hP hvs h)
    have hNeInProof : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact rEqZero
      obtain ⟨b0Impl, hb0Impl, hExistsMemEqSupHsupp⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := hidImpl (b0Impl.erase v) (Finsupp.erase_same)
      rw [h0, hLogHeight_12, hExistsMemEqSupHsupp, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp hb0Impl) (by simpa using h1)
    have hScIdentity_4 : ω' v = ω v := hω v (by omega)
    refine hNeInProof (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using hLeadIdentity) ?_ ?_)
    · intro b' hb'
      have hHzeroIdentity := hzeroImpl _ hLeadIdentity b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, hidImpl b' hHzeroIdentity]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [finsuppIdentity_39, finsuppIdentity_39, hScIdentity_4] at h1
      constructor
      · omega
      · omega
    · intro σ hPowBound_95 c hc
      have hσ' := hSupportedIdentity σ hPowBound_95 _ hLeadIdentity
      have hcvImpl := hzeroImpl _ hσ' c hc
      have h1 := coeffEqLead hvs σ (hEqInProof_36 σ hPowBound_95) (fun b hb c => hSupportedIdentity σ hPowBound_95 _ (hmonImpl b hb c)) hk hcvImpl
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ hPowBound_95 _ hC
      rw [finsuppIdentity_39] at h2
      omega
end Induction

section Witt
variable {p : ℕ} [Fact p.Prime]

private theorem wittVectorEqN {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]

private theorem coeffMemT {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (hZImpl : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, hZImpl i⟩
  have hMBound_7 : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have realInProof_34 : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← hMBound_7, ← realInProof_34, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2

variable {K ι : Type} [Field K] {m : ℕ}

private def elimInr_14 (l : ι) : elimInr fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

private def evalIdentity_10 (a : ι → ℕ) : (idealMvPowerSeries K fun _ : ι => m + 1) →ₐ[K] idealMvPowerSeries K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) + aevalIdentity p _ K l)

omit [Fact p.Prime] in
private theorem aevalIdentityEqZero (l : ι) (i : ℕ) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : elimInr fun _ : ι => m + 1) else 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem evalIdentity_283 (a : ι → ℕ) (u : elimInr fun _ : ι => m + 1) :
    evalIdentity_10 (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) + aevalIdentity p _ K u.1.1).coeff u.1.2 := by
  simp only [evalIdentity_10, ev]
  exact aeval_X _ _

private theorem evalIdentity_281 (a : ι → ℕ) (u : elimInr fun _ : ι => m + 1) :
    evalIdentity_10 (p := p) (K := K) a (X u) - X u ∈
      supported K {w : elimInr fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := evalIdentity_283 (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) + aevalIdentity p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : elimInr fun _ : ι => m + 1 | w.1.2 < j}
  rw [coeffEqWittVector_4]
  convert coeffMemT (supported K {w : elimInr fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)))
    (Z := WittVector.init j (aevalIdentity p _ K l)) ?_ ?_ j
    using 1
  · rw [aevalIdentityEqZero, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (idealMvPowerSeries K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [wittVectorEqCoeff_32, aevalIdentityEqZero]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : elimInr fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _

private theorem evalIdentity_290 (a : ι → ℕ) (l : ι) :
    evalIdentity_10 (p := p) (K := K) (m := m) a (X (elimInr_14 l)) = C (a l : K) + X (elimInr_14 l) := by
  rw [evalIdentity_283]
  change ((a l : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) + aevalIdentity p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, wittVectorEqN, aevalIdentityEqZero,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl

end Witt

section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}

private def cardEquivFin_2 (v : elimInr fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)

private theorem injectiveInProof_133 : Function.Injective (cardEquivFin_2 (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [cardEquivFin_2] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst hjj
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl

private theorem valueEqZero_452 {v : elimInr fun _ : ι => m + 1}
    (h : cardEquivFin_2 v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [cardEquivFin_2] at h
  omega

private theorem cardStrictBound_6 (v : elimInr fun _ : ι => m + 1) : cardEquivFin_2 v < card ι + card ι * m := by
  have hvImpl : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ hvImpl
  simp only [cardEquivFin_2]
  rw [mul_comm (card ι) m]
  omega

omit [Fintype ι] in
private theorem injectiveElimInr_6 : Function.Injective (elimInr_14 (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : elimInr fun _ : ι => m + 1 => v.1.1) h
  simpa [elimInr_14] using this

omit [Fact p.Prime] [Fintype ι] in
private theorem finsuppEqDegree_3 (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain elimInr_14 b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [elimInr_14, Finsupp.degree_apply, Finsupp.sum]

end Base

section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}

private def normLePow (B : ℕ) : Set ((idealMvPowerSeries K fun _ : ι => m + 1) →ₐ[K] idealMvPowerSeries K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = evalIdentity_10 (p := p) a}

private theorem supportFinsupp_2 (supportedInProof_2 : MvPolynomialTotalDegreeCondition_15) {B d : ℕ} (hBLtP : B < p) (hB : 2 * card ι * d < B)
    (f : idealMvPowerSeries K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | cardEquivFin_2 w < card ι})
    (hτ : p ^ m < 2 * τ)
    (hdegImpl : ∀ b ∈ f.support,
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (hordImpl : ∀ σ ∈ normLePow (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (elimInr fun _ : ι => m + 1)) ⊆ Set.range (elimInr_14 (m := m)) := by
    intro w hw
    have hk : cardEquivFin_2 w < card ι := (mem_supported.mp hf) hw
    have h0 := valueEqZero_452 hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (elimInr_14 (m := m))
    (injectiveElimInr_6 (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have hCardIdentity_31 : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hBLtP
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hBLtP
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine supportedInProof_2 K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (elimInr_14 (m := m)) b ∈ (rename (elimInr_14 (m := m)) g).support := by
      rw [support_rename_of_injective (injectiveElimInr_6 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := hdegImpl _ hb'
    rw [finsuppEqDegree_3] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [hCardIdentity_31]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have hMonomialIdentity : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using hMonomialIdentity
    have hcomp : (evalIdentity_10 (p := p) (K := K) (m := m) a').comp (rename (elimInr_14 (m := m))) =
        (rename (elimInr_14 (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, evalIdentity_290,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (elimInr_14 (m := m)) b ∈
        (evalIdentity_10 (p := p) (K := K) (m := m) a' (rename (elimInr_14 (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (injectiveElimInr_6 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := hordImpl _ ⟨a', ha', rfl⟩ _ hmem
    rwa [finsuppEqDegree_3] at this

end Main

end PrimeCharPCondition_62

open PrimeCharPCondition_62 in
theorem injectiveCard : PrimeCharPCondition_62 := by
  intro supportedInProof_2 p _ m B d K ι _ _ _ f hBLtP hB hf hordImpl
  classical
  refine fEqZero_25 (cardEquivFin_2 (ι := ι) (m := m)) injectiveInProof_133 (card ι)
    (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : elimInr fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (normLePow (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v hvImpl
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [cardEquivFin_2, h0, zero_mul, zero_add] at hvImpl
      exact absurd hvImpl (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (evalIdentity_281 a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change cardEquivFin_2 w < cardEquivFin_2 u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold cardEquivFin_2
    omega
  · intro g τ hg hτ hdegImpl hg'
    exact supportFinsupp_2 supportedInProof_2 hBLtP hB g τ hg hτ hdegImpl hg'
  · rw [mem_supported]
    intro w _
    exact cardStrictBound_6 w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact hordImpl a ha c hc

end Arithmetic.FixedDegree
