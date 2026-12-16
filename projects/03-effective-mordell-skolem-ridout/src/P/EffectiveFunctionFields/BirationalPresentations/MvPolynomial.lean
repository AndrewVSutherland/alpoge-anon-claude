module
public import P.EffectiveFunctionFields.BirationalPresentations.BirationalData
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.EffectiveForm

abbrev DegreesCarrier (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev DegreesCarrier_2 (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace DegreesCarrier
variable {ζ φ : Type}

abbrev inlInr_129 (f : φ × Bool) (s : Bool) : DegreesCarrier ζ φ := .inl (f, s)
abbrev inrInl_43 (f : φ × Bool) (s : Bool) (i : ζ) : DegreesCarrier ζ φ := .inr (.inl (f, s, i))
abbrev inrInl_44 (f : φ × Bool) : DegreesCarrier ζ φ := .inr (.inr (.inl f))
abbrev inrInl_51 (f : φ × Bool) : DegreesCarrier ζ φ := .inr (.inr (.inr (.inl f)))
abbrev inrInProof_24 : DegreesCarrier ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev inrInProof_34 : DegreesCarrier ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev inrInProof_26 : DegreesCarrier ζ φ := .inr (.inr (.inr (.inr 2)))

end DegreesCarrier

namespace DegreesCarrier_2
variable {ι φ : Type}

abbrev inlInr_128 (l : ι) : DegreesCarrier_2 ι φ := .inl l
abbrev inrInl_45 (f : φ) : DegreesCarrier_2 ι φ := .inr (.inl f)
abbrev inrInProof_8 (f : φ × Bool) (s : Bool) : DegreesCarrier_2 ι φ := .inr (.inr (.inl (f, s)))
abbrev inrInProof_27 : DegreesCarrier_2 ι φ := .inr (.inr (.inr 0))
abbrev inrInProof_28 : DegreesCarrier_2 ι φ := .inr (.inr (.inr 1))

end DegreesCarrier_2

open DegreesCarrier DegreesCarrier_2

variable {ι ζ φ : Type} [Fintype φ]

def mvPolynomialInProof_699 (A : ℕ) : MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (inrInl_44 f)) * X (.inl (inlInr_129 f true)) ^ A * X (.inr (inrInl_45 f.1))

abbrev DegreesCarrierCarrier (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def mvPolynomialInProof_753 (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    DegreesCarrierCarrier ζ φ → MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ
  | .inl f => X (.inr (inrInl_45 f)) * X (.inr (inlInr_128 (β f))) - 1
  | .inr (.inl q) => X (.inl (inlInr_129 q.1 q.2)) * X (.inr (inrInProof_8 q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl inrInProof_34) * X (.inr inrInProof_27) - 1
  | .inr (.inr (.inl true)) => X (.inr inrInProof_28) * mvPolynomialInProof_699 A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (inrInl_43 q.1 q.2.1 q.2.2)) -
      X (.inl (inlInr_129 q.1 q.2.1)) * X (.inr (inlInr_128 (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl inrInProof_34) * mvPolynomialInProof_699 A - X (.inl inrInProof_24) *
      (∑ f : φ × Bool, X (.inl (inrInl_51 f)) * X (.inl (inlInr_129 f false)) ^ A *
        X (.inr (inrInl_45 f.1)) + X (.inl inrInProof_26) * mvPolynomialInProof_699 A)

def mvPolynomialInProof_535 (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ) :=
  rename (fun l => Sum.inr (inlInr_128 l)) '' S ∪ Set.range (mvPolynomialInProof_753 z β A)

theorem idealIffAevalCondition {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    AevalCondition_11 (Ideal.span T) x ↔ AevalCondition_7 T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem aevalConditionIff {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ → R) :
    AevalCondition_7 (mvPolynomialInProof_535 S z β A) x ↔
      AevalCondition_7 S (fun l => x (.inr (inlInr_128 l))) ∧ ∀ r, aeval x (mvPolynomialInProof_753 z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem aevalConditionGtElim {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : AevalCondition_7 S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (hFrameIdentity_4 : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    AevalCondition_7 (mvPolynomialInProof_535 S z β A)
      (Sum.elim (fun l : DegreesCarrier ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have hn0Impl : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have hM0Impl : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (aevalConditionIff _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : DegreesCarrier ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (mvPolynomialInProof_699 A : MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ) = Θ := by
    simp [mvPolynomialInProof_699, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [mvPolynomialInProof_753, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [hn0Impl]
  · simp [hM0Impl]
  · simp [hFrameIdentity_4]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem aevalIdentityEqBottom (l : L) :
    (aevalIdentity p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : elimInr fun _ : L => 2) := by
  simp [aevalIdentity]
  rfl

private def grpOverInr (p : ℕ) (K : Type) [Field K] (l : L) : idealMvPowerSeries K fun _ : L => 2 :=
  (aevalIdentity p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem coeffIdentity_9 [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : Pt p L S)
    (l : L) : ev K _ x (grpOverInr p K l) = (x l).coeff 0 ^ p := by
  rw [grpOverInr, map_pow, aevalIdentityEqBottom]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem submoduleDepMembership_3 [Fact p.Prime] (ω : L → ℝ) (l : L) :
    grpOverInr p K l ∈ submoduleDep p (fun _ : L => 2) K ω (ω l) := by
  refine depIffSupport.2 fun a ha => ?_
  have hvImpl : a ∈ (X (⟨(l, 0), two_pos⟩ : elimInr fun _ : L => 2) ^ p : idealMvPowerSeries K fun _ : L => 2).support := by
    rwa [grpOverInr, aevalIdentityEqBottom] at ha
  rw [support_X_pow] at hvImpl
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 hvImpl]
  unfold asIdealEqP
  erw [Finsupp.weight_single]
  simp only [natDegreeBound, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem qMemSubmoduleDep_26 [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : idealMvPowerSeries K fun _ : L => 2} (hQ : Q ∈ submoduleDep_2 p (fun _ : L => 2) K 1 γ) :
    Q ∈ submoduleDep p (fun _ : L => 2) K ω (s * γ) := by
  refine depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe h a).trans_eq ?_
  rw [← depIffSupport_2.1 hQ a ha, asIdealEqP, asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem qMemDep_2 [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K fun _ : L => 2}
    (hQ : Q ∈ submoduleDep p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ submoduleDep p (fun _ : L => 2) K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

end degrees

private def elimInlInr_2 (f : φ × Bool) (s : Bool) : Option ζ → DegreesCarrier ζ φ :=
  fun o => o.elim (inlInr_129 f s) (inrInl_43 f s)

omit [Fintype φ] in
private theorem injectiveInProof_227 (f : φ × Bool) (s : Bool) :
    Function.Injective (elimInlInr_2 (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [elimInlInr_2]

private theorem coeffNeZero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open ResidueGeometry (PrimeFieldClosure) in
theorem idealSpan_23 [Finite ζ] (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (idealSpan_48 : PrimeSubfieldCondition_8 (Ideal.span S) z β k) {k' : ℕ}
    {τ : DegreesCarrier ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (tendstoAtTop_25 : ∀ f, τ (inlInr_129 f true) ≤ s ∧ ∀ i, τ (inrInl_43 f true i) ≤ s)
    (inrInrInl : ∀ f, τ inrInProof_34 + τ (inrInl_44 f) + 2 * k * s ≤ γ) :
    PrimeSubfieldCondition_30 (Ideal.span (mvPolynomialInProof_535 S z β (2 * k))) inrInProof_24 k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have relativeFormAvoidsCenters : AvoidsCenters p (PrimeFieldClosure p) 2 := (hGGIndepHspanHsize p (PrimeFieldClosure p) 2).2.2.2.2
  have hdiscInProof_3 : InjectiveSubmoduleDepCondition p (PrimeFieldClosure p) 2 := (hGGIndepHspanHsize p (PrimeFieldClosure p) 2).2.2.2.1
  let logMax_2 : WittVector p (PrimeFieldClosure p) →+* PrimeFieldClosure p := (frobenius (PrimeFieldClosure p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, logMax_2 a = a.coeff 0 ^ p := fun a => by
    simp [logMax_2, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : Pt p (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (PrimeFieldClosure p), aeval x (mvPolynomialInProof_699 (2 * k)) =
      ∑ f : φ × Bool, x (.inl (inrInl_44 f)) * x (.inl (inlInr_129 f true)) ^ (2 * k) *
        x (.inr (inrInl_45 f.1)) := fun x => by
    simp [mvPolynomialInProof_699]
  have hfacts : ∀ x : Pt p (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (PrimeFieldClosure p),
      AevalCondition_11 (Ideal.span (mvPolynomialInProof_535 S z β (2 * k))) x →
      AevalCondition_11 (Ideal.span S) (fun l => x (.inr (inlInr_128 l))) ∧
      (∀ f s, x (.inl (inlInr_129 f s)) * x (.inr (inrInProof_8 f s)) = 1) ∧
      (∀ f, x (.inr (inrInl_45 f)) * x (.inr (inlInr_128 (β f))) = 1) ∧
      (∀ f s i, x (.inl (inrInl_43 f s i)) =
        x (.inl (inlInr_129 f s)) * x (.inr (inlInr_128 (z f.1 i)))) ∧
      x (.inl inrInProof_34) * x (.inr inrInProof_27) = 1 ∧
      x (.inr inrInProof_28) * aeval x (mvPolynomialInProof_699 (2 * k)) = 1 ∧
      x (.inl inrInProof_34) * aeval x (mvPolynomialInProof_699 (2 * k)) = x (.inl inrInProof_24) *
        (∑ f : φ × Bool, x (.inl (inrInl_51 f)) * x (.inl (inlInr_129 f false)) ^ (2 * k) *
          x (.inr (inrInl_45 f.1)) + x (.inl inrInProof_26) * aeval x (mvPolynomialInProof_699 (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (aevalConditionIff x).1 ((idealIffAevalCondition _ x).1 hx)
    refine ⟨(idealIffAevalCondition _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [mvPolynomialInProof_753, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [mvPolynomialInProof_753, sub_eq_zero] using h (.inl f)
    · simpa [mvPolynomialInProof_753, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [mvPolynomialInProof_753, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [mvPolynomialInProof_753, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [mvPolynomialInProof_753, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : Pt p (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (PrimeFieldClosure p),
      AevalCondition_11 (Ideal.span (mvPolynomialInProof_535 S z β (2 * k))) x →
      ∀ f, (x (.inr (inlInr_128 (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    coeffNeZero ((mul_comm _ _).trans ((hfacts x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, hDegreeLeMul, hAevalDistinct_5, hREqLeAntisymm⟩ := idealSpan_48 p hkp _ (hfacts x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' hUnivIdentity_3 twoPos_7 twoPos_6 using fun f => relativeFormAvoidsCenters k (R f) two_pos (hDegreeLeMul f)
  let Q : φ × Bool → Bool → idealMvPowerSeries (PrimeFieldClosure p) fun _ : DegreesCarrier ζ φ => 2 :=
    fun f s => pull p (PrimeFieldClosure p) 2 (elimInlInr_2 f s) (R' f.1)
  have hValGt : ∀ x : Pt p (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (PrimeFieldClosure p),
      AevalCondition_11 (Ideal.span (mvPolynomialInProof_535 S z β (2 * k))) x → ∀ f s,
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (Q f s) =
        logMax_2 (x (.inl (inlInr_129 f s))) ^ (2 * k) * logMax_2 (x (.inr (inrInl_45 f.1))) *
          mvPolynomialIteratedPreimage p z β R (fun l => x (.inr (inlInr_128 l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, hbeta, hprodImpl, -⟩ := hfacts x hx
    have hb := congrArg logMax_2 (hbeta f.1)
    rw [map_mul, map_one] at hb
    have h1 := (hdiscInProof_3 _ (injectiveInProof_227 (ζ := ζ) f s)).2.2.1 (PrimeFieldClosure p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := twoPos_6 f.1 (PrimeFieldClosure p) ((fun l => x (.inl l)) ∘ elimInlInr_2 f s)
      (fun i => x (.inr (inlInr_128 (z f.1 i)))) (coeffNeZero (hden f s)) (hprodImpl f s)
    have hcancelImpl : ∀ c b t e : PrimeFieldClosure p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (pull p (PrimeFieldClosure p) 2 (elimInlInr_2 f s) (R' f.1)) = _
    rw [h1, h2, mvPolynomialIteratedPreimage, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact hcancelImpl _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (hfacts x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : Pt p (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (PrimeFieldClosure p),
      AevalCondition_11 (Ideal.span (mvPolynomialInProof_535 S z β (2 * k))) x →
      ∀ (c : φ × Bool → DegreesCarrier ζ φ) (s : Bool),
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (∑ f, grpOverInr p (PrimeFieldClosure p) (c f) * Q f s) =
        (∑ f : φ × Bool, logMax_2 (x (.inl (c f))) * logMax_2 (x (.inl (inlInr_129 f s))) ^ (2 * k) *
          logMax_2 (x (.inr (inrInl_45 f.1)))) *
          mvPolynomialIteratedPreimage p z β R (fun l => x (.inr (inlInr_128 l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, coeffIdentity_9, ← hbw, hValGt x hx f s,
      hREqLeAntisymm _ (hfacts x hx).1 (hβ x hx) f.1 f₀]
    ring
  have hSubfield_2 : ∀ x : Pt p (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (PrimeFieldClosure p),
      logMax_2 (aeval x (mvPolynomialInProof_699 (2 * k))) = ∑ f : φ × Bool, logMax_2 (x (.inl (inrInl_44 f))) *
        logMax_2 (x (.inl (inlInr_129 f true))) ^ (2 * k) * logMax_2 (x (.inr (inrInl_45 f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have hAlgebraMapIdentity_16 : ∀ f, Q f true ∈ submoduleDep p _ (PrimeFieldClosure p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (hdiscInProof_3 _ (injectiveInProof_227 f true)).1 τ _ _ (qMemSubmoduleDep_26 (fun o => by
      cases o with
      | none => exact (tendstoAtTop_25 f).1
      | some i => exact (tendstoAtTop_25 f).2 i) (hUnivIdentity_3 f.1))
  have hLeTransIdentity_54 : ∀ f s, Q f s ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (hdiscInProof_3 _ (injectiveInProof_227 f s)).1 1 _ _ (qMemSubmoduleDep_26 (fun _ => le_rfl) (hUnivIdentity_3 f.1))
  have hAddEqHk_2 : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hdegImpl : ∀ f s, grpOverInr p (PrimeFieldClosure p) (inrInl_44 f) * Q f s ∈
      submoduleDep p _ (PrimeFieldClosure p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    mulMemDep (submoduleDepMembership_3 1 _) (hLeTransIdentity_54 f s)
  refine ⟨grpOverInr p _ inrInProof_34 * ∑ f, grpOverInr p _ (inrInl_44 f) * Q f true,
    ∑ f, grpOverInr p _ (inrInl_51 f) * Q f false +
      grpOverInr p _ inrInProof_26 * ∑ f, grpOverInr p _ (inrInl_44 f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => qMemDep_2 (mulMemDep (submoduleDepMembership_3 τ _)
      (mulMemDep (submoduleDepMembership_3 τ _) (hAlgebraMapIdentity_16 f))) ?_
    have := inrInrInl f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => qMemDep_2 (mulMemDep (submoduleDepMembership_3 1 _) (hdegImpl f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      qMemDep_2 (mulMemDep (submoduleDepMembership_3 1 _) (hLeTransIdentity_54 f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        qMemDep_2 (mulMemDep (submoduleDepMembership_3 1 _) (hdegImpl f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, hmodImpl, hinv, -⟩ := hfacts x₀ hx₀
    have hM := congrArg logMax_2 hmodImpl
    have hΘ := congrArg logMax_2 hinv
    rw [map_mul, map_one] at hM hΘ
    rw [hSubfield_2] at hΘ
    rw [map_mul, coeffIdentity_9, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (hAevalDistinct_5 f₀))
  · intro x hx
    have hrel := congrArg logMax_2 (hfacts x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, hSubfield_2] at hrel
    rw [map_mul, map_add, map_mul, coeffIdentity_9, coeffIdentity_9, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination mvPolynomialIteratedPreimage p z β R (fun l => x (.inr (inlInr_128 l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem boundedDegree (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_2 : Bounded 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem boundedDegree_21 (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (boundedDegree_2 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((boundedDegree_2 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem boundedDegree_6 (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeMvPolynomial_114 (a b c : σ) (A : ℕ) :
    Bounded (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := boundedDegree_3 (boundedDegree_3 (boundedDegreeMvPolynomial a)
    ((boundedDegree_2 σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (boundedDegreeMvPolynomial b) A)) (boundedDegreeMvPolynomial c)
  exact boundedDegree (by omega) h

private theorem boundedDegreeMembership_2 {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, Bounded g (f i)) : Bounded (g + Fintype.card τ) (∑ i, f i) :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem mvPolynomialInProof_593 {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : BoundedDegreeCondition_7 g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : BoundedDegreeCondition_7 g' (mvPolynomialInProof_535 S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : Bounded (A + 2 + c)
      (mvPolynomialInProof_699 A : MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ) :=
    boundedDegreeMembership_2 _ fun _ => boundedDegreeMvPolynomial_114 _ _ _ A
  have hprodImpl : ∀ a b : DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ, Bounded 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => boundedDegree_3 (boundedDegreeMvPolynomial a) (boundedDegreeMvPolynomial b)
  have hunit : ∀ a b : DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ,
      Bounded g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    boundedDegree (by omega) (boundedDegree_21 (hprodImpl a b) (boundedDegree (by omega) boundedDegreeMvPolynomial_2))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact boundedDegree hg ((boundedDegree_2 ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeMvPolynomial _) hθ)
      (boundedDegree (by omega) boundedDegreeMvPolynomial_2))
  · exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree (by omega) (boundedDegreeMvPolynomial _))
      (hprodImpl _ _))
  · have hsum : Bounded (A + 2 + c) (∑ f : φ × Bool, X (.inl (inrInl_51 f)) *
        X (.inl (inlInr_129 f false)) ^ A * X (.inr (inrInl_45 f.1)) :
          MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ) :=
      boundedDegreeMembership_2 _ fun _ => boundedDegreeMvPolynomial_114 _ _ _ A
    have hmuImpl : Bounded (1 + (A + 2 + c)) (X (.inl inrInProof_26) * mvPolynomialInProof_699 A :
        MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ) := boundedDegree_3 (boundedDegreeMvPolynomial _) hθ
    have hinImpl := boundedDegree_6 (boundedDegree (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) hmuImpl
    have hU := boundedDegree_3 (boundedDegreeMvPolynomial (σ := DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) (.inl inrInProof_24)) hinImpl
    have hM : Bounded (1 + (A + 2 + c)) (X (.inl inrInProof_34) * mvPolynomialInProof_699 A :
        MvPolynomial (DegreesCarrier ζ φ ⊕ DegreesCarrier_2 ι φ) ℤ) := boundedDegree_3 (boundedDegreeMvPolynomial _) hθ
    have h := boundedDegree_21 (boundedDegree (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [mvPolynomialInProof_753]
    exact boundedDegree (by omega) h

omit [Fintype φ] in
theorem cardIdentity_117 [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (DegreesCarrier ζ φ) + Fintype.card (DegreesCarrier_2 ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end Arithmetic.CurveReduction.EffectiveFormImpl
