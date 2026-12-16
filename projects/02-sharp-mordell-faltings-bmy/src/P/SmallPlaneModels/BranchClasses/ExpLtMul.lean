module
public import P.SmallPlaneModels.BranchClasses.PrimeSubfieldCarrierCondition

@[expose] public section

noncomputable section

open NumberField Module AbcStatement
open Arithmetic.modularFormCard (logDiscr)

namespace Arithmetic.CurveReduction

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section placeDistinct

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : Type} {e : ζ → A}

private def SubmoduleDepSubfieldCondition (p : ℕ) [Fact p.Prime] (e : ζ → A) (γ : ℝ) (r : SubfieldCarrier p A) : Prop :=
  ∃ R ∈ submoduleDep p (fun _ : ζ => 2) (ResidueGeometry.PrimeFieldClosure p) 1 γ,
    ∀ y : IsPointWittVectorCondition p A, r y = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ζ => 2) (fun i => y (e i)) R

private theorem SubmoduleDepSubfieldCondition.mono {γ γ' : ℝ} {r : SubfieldCarrier p A} (h : SubmoduleDepSubfieldCondition p e γ r) (hγ : γ ≤ γ') :
    SubmoduleDepSubfieldCondition p e γ' r := by
  obtain ⟨R, hR, hr⟩ := h
  exact ⟨R, depIffSupport.2 fun a ha => (depIffSupport.1 hR a ha).trans hγ, hr⟩

private theorem SubmoduleDepSubfieldCondition.mul {γ γ' : ℝ} {r s : SubfieldCarrier p A} (hr : SubmoduleDepSubfieldCondition p e γ r) (hs : SubmoduleDepSubfieldCondition p e γ' s) :
    SubmoduleDepSubfieldCondition p e (γ + γ') (r * s) := by
  obtain ⟨R, hR, hr⟩ := hr
  obtain ⟨S, hS, hs⟩ := hs
  exact ⟨R * S, mulMemDep hR hS, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩

private theorem submoduleZeroMem_3 : SubmoduleDepSubfieldCondition p e 0 1 :=
  ⟨1, by simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ζ => 2) (ResidueGeometry.PrimeFieldClosure p) 1 0)) 0,
    fun y => by simp⟩

private def zMod_123 (i : ζ) (j : ℕ) (hj : j < 2) : elimInr fun _ : ζ => 2 := ⟨(i, j), hj⟩

private theorem powGtCoeff_2 (i : ζ) {j : ℕ} (hj : j < 2) :
    SubmoduleDepSubfieldCondition p e ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2) fun y : IsPointWittVectorCondition p A => (y (e i)).coeff j := by
  refine ⟨MvPolynomial.X (zMod_123 i j hj), depIffSupport.2 fun a ha => ?_, fun y => by simp only [ev, aeval_X]; rfl⟩
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [asIdealEqP, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul]
    exact le_refl _
  · exact absurd rfl ha

private theorem cardGtCoeff {Z : Set A} (hZImpl : Z ⊆ Set.range e) {j : ℕ} (hj : j < 2) (s : Multiset A)
    (hs : ∀ z ∈ s, z ∈ Z) :
    SubmoduleDepSubfieldCondition p e (s.card * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2))
      (s.map fun z => fun y : IsPointWittVectorCondition p A => (y z).coeff j).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (submoduleZeroMem_3 : SubmoduleDepSubfieldCondition p e 0 1)
  | cons a s ih =>
    obtain ⟨i, rfl⟩ := hZImpl (hs _ (Multiset.mem_cons_self _ s))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((powGtCoeff_2 i hj).mul (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem submoduleSpanInduction_6 {Z : Set A} (hZImpl : Z ⊆ Set.range e) {n : ℕ} {r : SubfieldCarrier p A}
    (hr : r ∈ submoduleInProof_17 p Z n) : SubmoduleDepSubfieldCondition p e (n / p) r := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s, t, hs, ht, hn, rfl⟩ := hr
    have h0 : (⇑(depthInProof_2 p) : A → SubfieldCarrier p A) = fun z y => (y z).coeff 0 := by
      funext z y
      simp
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hn' : (s.card : ℝ) + p * t.card ≤ n := by exact_mod_cast hn
    rw [h0]
    refine ((cardGtCoeff hZImpl (j := 0) (by norm_num) s hs).mul
      (cardGtCoeff hZImpl (j := 1) (by norm_num) t ht)).mono ?_
    rw [le_div_iff₀ hp]
    calc _ = (s.card : ℝ) + p * t.card := by field_simp; ring
      _ ≤ n := hn'
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR, hr⟩ := hr
    obtain ⟨S, hS, hs⟩ := hs
    exact ⟨R + S, Submodule.add_mem _ hR hS, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
  | smul c r _ hr =>
    obtain ⟨R, hR, hr⟩ := hr
    exact ⟨c • R, Submodule.smul_mem _ c hR, fun y => by rw [Pi.smul_apply, hr, map_smul]⟩

end placeDistinct

private def pointFractionRing {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : AevalCondition_11 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) : A →+* S :=
  (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom.liftOfSurjective hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩

private theorem ringHomLiftOfSurjectiveCompApplyEq {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : AevalCondition_11 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) (l : ι) : pointFractionRing hg x hx (g l) = x l := by
  have h := RingHom.liftOfSurjective_comp_apply (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩ (X l)
  simpa [pointFractionRing] using h

theorem expLtMul (overInProof_24 : IdealMvPolynomialCondition_17) {A φ : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Finite φ] {Z : φ → Set A} (hZImpl : ∀ f, (Z f).Finite) {β : φ → A} (hβ : ∀ f, IsUnit (β f))
    (idealSpan_48 : PrimeSubfieldCarrierCondition Z β) {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {d : ℕ}
    (hd : ∀ o, finrank ℚ (F o) = d) {J : Ω → ℝ} (t : ∀ o, A →+* F o)
    (ht' : ∀ a : A, ∃ C : ℝ, ∀ o, ht (t o a) ≤ C * max 1 (J o)) (hJImpl : ∀ o, 1 ≤ J o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), logDiscr (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ Z (b w), w (t o z) ≤ 1) → (∀ v, ∀ z ∈ Z (a v), v (t o z) ≤ Real.exp (ρ * J o)) →
      infinitePlaceMult_2 (fun f => t o (β f)) a b < δ * J o := by
  classical
  have : Fintype φ := Fintype.ofFinite φ
  obtain ⟨k, hk⟩ := idealSpan_48
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  let T : Finset A := s ∪ (Set.finite_iUnion hZImpl).toFinset ∪ Finset.univ.image β ∪ {0}
  have hsTImpl : ∀ a ∈ s, a ∈ T := fun a ha => by simp [T, ha]
  have hZT : ∀ f, ∀ a ∈ Z f, a ∈ T := fun f a ha => by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact Or.inl (Or.inl (Or.inr ⟨f, ha⟩))
  have logInProof_149 : ∀ f, β f ∈ T := fun f => by simp [T]
  have hMultiset : (0 : A) ∈ T := by simp [T]
  have hg : Function.Surjective (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A) := by
    rw [← AlgHom.range_eq_top, aeval_range, eq_top_iff, ← hs]
    exact Algebra.adjoin_mono fun a ha => ⟨⟨a, hsTImpl a ha⟩, rfl⟩
  let I : Ideal (MvPolynomial T ℤ) := RingHom.ker (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A)
  have hlift : ∀ {S : Type} [CommRing S] (x : T → S) (hx : AevalCondition_11 I x) (l : T), pointFractionRing hg x hx l.1 = x l :=
    fun x hx l => ringHomLiftOfSurjectiveCompApplyEq hg x hx l
  let z : φ → T → T := fun f i => if (i : A) ∈ Z f then i else ⟨0, hMultiset⟩
  let β' : φ → T := fun f => ⟨β f, logInProof_149 f⟩
  have hByIdentity_132 : PrimeSubfieldCondition_8 I z β' k := by
    intro p _ hp x₀ hx₀ _
    obtain ⟨Φ, mvPowerSeriesConstantCoeff_4, hΦ⟩ := hk p hp (pointFractionRing hg x₀ hx₀)
    choose r hr hHahnSeriesIdentity_5 using hΦ
    have hrep : ∀ f, SubmoduleDepSubfieldCondition p (fun i => (z f i : A)) (k : ℝ) (r f) := fun f => by
      have h := submoduleSpanInduction_6 (e := fun i => (z f i : A))
        (fun a ha => ⟨⟨a, hZT f a ha⟩, by simp [z, ha]⟩) (hr f)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
    choose R hR sqrtCard_3 using hrep
    have key : ∀ x (hx : AevalCondition_11 I x) f, mvPolynomialIteratedPreimage p z β' R x f = Φ (pointFractionRing hg x hx) := by
      intro x hx f
      have e1 : x (β' f) = pointFractionRing hg x hx (β f) := (hlift x hx (β' f)).symm
      have e2 : (fun i => x (z f i)) = fun i => pointFractionRing hg x hx (z f i : A) :=
        funext fun i => (hlift x hx _).symm
      show (x (β' f)).coeff 0 ^ p * ev _ _ (fun i => x (z f i)) (R f) = _
      rw [e1, e2, hHahnSeriesIdentity_5 f]
      simp only [Pi.mul_apply, Pi.pow_apply, depthEqCoeff, sqrtCard_3 f]
    refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
    rw [key x₀ hx₀ f]
    exact mvPowerSeriesConstantCoeff_4
  choose subringMvPolynomial_2 hCf using ht'
  obtain ⟨ρ, hρ, hLamBound_4⟩ := overInProof_24 T T φ I z β' k hByIdentity_132 d δ hδ (∑ l : T, max 0 (subringMvPolynomial_2 l))
  refine ⟨ρ, hρ, fun o a b hOneLeLogDiscr hb ha => ?_⟩
  have hJ0Impl : 0 ≤ J o := zero_le_one.trans (hJImpl o)
  refine hLamBound_4 (F o) (hd o) (J o) (fun l => t o l) a b hOneLeLogDiscr ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := MvPolynomial.comp_aeval_apply (f := (Subtype.val : T → A)) (t o).toIntAlgHom q
    rw [RingHom.mem_ker.1 hq, map_zero] at h
    exact h.symm
  · intro l
    calc ht (t o l) ≤ subringMvPolynomial_2 l * max 1 (J o) := hCf l o
      _ = subringMvPolynomial_2 l * J o := by rw [max_eq_right (hJImpl o)]
      _ ≤ max 0 (subringMvPolynomial_2 l) * J o := mul_le_mul_of_nonneg_right (le_max_right _ _) hJ0Impl
      _ ≤ (∑ l : T, max 0 (subringMvPolynomial_2 l)) * J o := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : T => max 0 (subringMvPolynomial_2 l)) (fun _ _ => le_max_left _ _) (Finset.mem_univ l)) hJ0Impl
  · exact fun f => ((hβ f).map (t o)).ne_zero
  · intro w i
    by_cases h : (i : A) ∈ Z (b w)
    · simpa [z, h] using hb w _ h
    · simp [z, h]
  · intro v i
    by_cases h : (i : A) ∈ Z (a v)
    · simpa [z, h] using ha v _ h
    · simpa [z, h] using (Real.exp_pos _).le

end Arithmetic.CurveReduction
