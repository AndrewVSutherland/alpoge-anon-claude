module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Index

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData

abbrev ChartAlgebraMapCondition (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (R : Type) [CommRing R]
    [Algebra k R] : Type :=
  {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}

private theorem oneIdentity_470 {t : ℕ} {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    secInProof (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [secInProof]

section Universal
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t} (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j)
  (σ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], ChartAlgebraMapCondition ρ b R → E.Pt R)
  (hσ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : ChartAlgebraMapCondition ρ b R),
    T.RelativeInequalityAt (E.proj (σ b R x)) b x.1)
  (hmapImpl : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : ChartAlgebraMapCondition ρ b R) (y : ChartAlgebraMapCondition ρ b S), (∀ l, y.1 l = f (x.1 l)) →
    E.map f (σ b R x) = σ b S y)

include hT in
private theorem mulEqAeval_8 {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : x b = 1 ∧ ∀ i, aeval x (ρ i) = 0) {u : R} (hu : u * x c = 1) :
    (fun l => u * x l) c = 1 ∧ ∀ i, aeval (fun l => u * x l) (ρ i) = 0 := by
  obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (hT b) hx.1 hx.2
  exact T.relativeInequalityAtIff (T.smul (hT c) hP hu)

include hT in
private theorem existsMvPolynomialAeval_3 (b c : Fin (r + 1)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra k V) (x : ChartAlgebraMapCondition ρ b V) (y : ChartAlgebraMapCondition ρ c V),
      (∀ l, x.1 l = x.1 c * y.1 l) ∧
      (∀ v : V, ∃ (p : MvPolynomial (Fin (r + 1)) k) (n : ℕ), aeval x.1 p = x.1 c ^ n * v) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x' : ChartAlgebraMapCondition ρ b R) (y' : ChartAlgebraMapCondition ρ c R),
        (∀ l, x'.1 l = x'.1 c * y'.1 l) → ∃ ψ : V →ₐ[k] R, ∀ l, ψ (x.1 l) = x'.1 l ∧ ψ (y.1 l) = y'.1 l := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let g : A := Ideal.Quotient.mk J (X c)
  let V := Localization.Away g
  let pt : Fin (r + 1) → V := fun l => algebraMap A V (Ideal.Quotient.mk J (X l))
  have hptImpl : ∀ p, aeval pt p = algebraMap A V (Ideal.Quotient.mk J p) := fun p => by
    have h : (aeval pt : MvPolynomial (Fin (r + 1)) k →ₐ[k] V) =
        (IsScalarTower.toAlgHom k A V).comp (Ideal.Quotient.mkₐ k J) :=
      MvPolynomial.algHom_ext fun l => by simp [pt]; rfl
    exact DFunLike.congr_fun h p
  have hb : pt b = 1 := by
    show algebraMap A V (Ideal.Quotient.mk J (X b)) = 1
    rw [← map_one (algebraMap A V), ← map_one (Ideal.Quotient.mk J)]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hρ : ∀ i, aeval pt (ρ i) = 0 := fun i => by
    have hmem : ρ i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [hptImpl, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  let w : V := IsLocalization.Away.invSelf g
  have hw : w * pt c = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf g
  refine ⟨V, inferInstance, inferInstance, ⟨pt, hb, hρ⟩, ⟨fun l => w * pt l, mulEqAeval_8 hT ⟨hb, hρ⟩ hw⟩, fun l => ?_,
    fun v => ?_, fun R _ _ x' y' hxy => ?_⟩
  · show pt l = pt c * (w * pt l)
    rw [← mul_assoc, mul_comm (pt c), hw, one_mul]
  · obtain ⟨⟨a, m⟩, hvImpl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) v
    change IsLocalization.mk' V a m = v at hvImpl
    subst hvImpl
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, n, ?_⟩
    show aeval pt p = pt c ^ n * _
    rw [hptImpl, ← IsLocalization.mk'_spec' V (Ideal.Quotient.mk J p) m, ← hn, map_pow]
  · have hkerImpl : J ≤ RingHom.ker (aeval x'.1 : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro p (rfl | ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one]
        rw [x'.2.1, sub_self]
      · exact x'.2.2 i
    let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval x'.1) fun p hp => hkerImpl hp
    have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval x'.1 p := fun p => rfl
    have hu : IsUnit (φ g) := by
      rw [hφ, aeval_X]
      exact IsUnit.of_mul_eq_one (y'.1 b) (by rw [← hxy b, x'.2.1])
    let ψ : V →ₐ[k] R := IsLocalization.Away.liftAlgHom g hu
    have hψ : ∀ a, ψ (algebraMap A V a) = φ a := fun a => by simp [ψ]
    have hIdealIdentity_3 : ∀ l, ψ (pt l) = x'.1 l := fun l => by
      show ψ (algebraMap A V _) = _
      rw [hψ, hφ, aeval_X]
    have hw' : ψ w * x'.1 c = 1 := by rw [← hIdealIdentity_3 c, ← map_mul, hw, map_one]
    refine ⟨ψ, fun l => ⟨hIdealIdentity_3 l, ?_⟩⟩
    show ψ (w * pt l) = y'.1 l
    rw [map_mul, hIdealIdentity_3, hxy l]
    linear_combination (y'.1 l) * hw'

include hT hσ in
private theorem subEqOfMul_2 {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] (x : ChartAlgebraMapCondition ρ b R)
    (y : ChartAlgebraMapCondition ρ c R) (hxy : ∀ l, x.1 l = x.1 c * y.1 l) :
    ∃ s : Fin t → Rˣ, σ b R x - σ c R y = E.submoduleLeSum (.ofMul s) := by
  obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (hT b) x.2.1 x.2.2
  have hu : y.1 b * x.1 c = 1 := by rw [mul_comm, ← hxy, x.2.1]
  have hPc : T.RelativeInequalityAt P c y.1 := by
    have h := T.smul (hT c) hP hu
    convert h using 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hxy l, ← mul_assoc, hu, one_mul]
  have h0 : E.proj (σ b R x - σ c R y) = 0 := by
    rw [map_sub, T.ext (hσ b R x) hP, T.ext (hσ c R y) hPc, sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 h0
  exact ⟨s.toMul, hs.symm⟩

include hmapImpl in
private theorem ofMulHsEq {b c : Fin (r + 1)} {V R : Type} [CommRing V] [Algebra k V] [CommRing R]
    [Algebra k R] (ψ : V →ₐ[k] R) (x : ChartAlgebraMapCondition ρ b V) (y : ChartAlgebraMapCondition ρ c V) (x' : ChartAlgebraMapCondition ρ b R)
    (y' : ChartAlgebraMapCondition ρ c R) (hx : ∀ l, x'.1 l = ψ (x.1 l)) (hy : ∀ l, y'.1 l = ψ (y.1 l)) (s : Fin t → Vˣ)
    (s' : Fin t → Rˣ) (hs : σ b V x - σ c V y = E.submoduleLeSum (.ofMul s))
    (hs' : σ b R x' - σ c R y' = E.submoduleLeSum (.ofMul s')) (ε : Option (Fin t × Bool)) :
    secInProof s' ε = ψ (secInProof s ε) := by
  have h : E.submoduleLeSum (.ofMul s') = E.map ψ (E.submoduleLeSum (.ofMul s)) := by
    rw [← hs', ← hs, map_sub, hmapImpl b V R ψ x x' hx, hmapImpl c V R ψ y y' hy]
  rw [E.carrierInProof_6] at h
  obtain rfl := Additive.ofMul.injective (E.hInjectiveIdentity h)
  exact unitsIdentity_3 (ψ : V →+* R) s ε

include hT hσ hmapImpl in
private theorem mvPolynomialIdentity_29 (b c : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ (n : ℕ) (A : MvPolynomial (Fin (r + 1)) k), ∀ (R : Type) [CommRing R] [Algebra k R] (x : ChartAlgebraMapCondition ρ b R)
      (y : ChartAlgebraMapCondition ρ c R), (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ,
      σ b R x - σ c R y = E.submoduleLeSum (.ofMul s) → aeval x.1 A = x.1 c ^ n * secInProof s ε := by
  obtain ⟨V, _, _, nodeInProof, eisensteinSeriesUpperHalfPlane, hrel, hnum, hlift⟩ := existsMvPolynomialAeval_3 hT b c
  obtain ⟨mvPolynomialInProof_9, hsvImpl⟩ := subEqOfMul_2 hT σ hσ nodeInProof eisensteinSeriesUpperHalfPlane hrel
  obtain ⟨A, n, hA⟩ := hnum (secInProof mvPolynomialInProof_9 ε)
  refine ⟨n, A, fun R _ _ x y hxy s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x y hxy
  rw [ofMulHsEq σ hmapImpl ψ nodeInProof eisensteinSeriesUpperHalfPlane x y (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) mvPolynomialInProof_9 s hsvImpl hs ε,
    ← (hψ c).1, ← map_pow, ← map_mul, ← hA, comp_aeval_apply]
  exact congrArg (fun f => aeval f A) (funext fun l => (hψ l).1.symm)

include hT hσ hmapImpl in
private theorem subEqOfMul (N₁ : ℕ)
    (A : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k)
    (hA : ∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : ChartAlgebraMapCondition ρ b R) (y : ChartAlgebraMapCondition ρ c R),
      (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.submoduleLeSum (.ofMul s) →
      aeval x.1 (A b c ε) = x.1 c ^ N₁ * secInProof s ε)
    (b b' b'' : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : ChartAlgebraMapCondition ρ b R) (x' : ChartAlgebraMapCondition ρ b' R),
      (∀ l, x.1 l = x.1 b' * x'.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ b' R x' = E.submoduleLeSum (.ofMul s) →
      x.1 b'' ^ m * (aeval x.1 (A b b'' ε) - x.1 b' ^ N₁ * aeval x'.1 (A b' b'' ε) * secInProof s ε) = 0 := by
  obtain ⟨V, _, _, nodeInProof, eisensteinSeriesUpperHalfPlane, hrel, -, hlift⟩ := existsMvPolynomialAeval_3 hT b b'
  obtain ⟨mvPolynomialInProof_9, hsvImpl⟩ := subEqOfMul_2 hT σ hσ nodeInProof eisensteinSeriesUpperHalfPlane hrel
  let W := Localization.Away (nodeInProof.1 b'')
  let φ : V →ₐ[k] W := IsScalarTower.toAlgHom k V W
  have hAevalIdentity_46 : ∀ {c : Fin (r + 1)} (z : ChartAlgebraMapCondition ρ c V),
      (fun l => φ (z.1 l)) c = 1 ∧ ∀ i, aeval (fun l => φ (z.1 l)) (ρ i) = 0 := fun z =>
    ⟨by simp [z.2.1], fun i => by rw [← comp_aeval_apply, z.2.2 i, map_zero]⟩
  let w : ChartAlgebraMapCondition ρ b W := ⟨fun l => φ (nodeInProof.1 l), hAevalIdentity_46 nodeInProof⟩
  let w' : ChartAlgebraMapCondition ρ b' W := ⟨fun l => φ (eisensteinSeriesUpperHalfPlane.1 l), hAevalIdentity_46 eisensteinSeriesUpperHalfPlane⟩
  let gi : W := IsLocalization.Away.invSelf (nodeInProof.1 b'')
  have hgi : gi * w.1 b'' = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  let z : ChartAlgebraMapCondition ρ b'' W := ⟨fun l => gi * w.1 l, mulEqAeval_8 hT w.2 hgi⟩
  have hAevalRename : ∀ l, w.1 l = w.1 b' * w'.1 l := fun l => by
    show φ _ = φ _ * φ _
    rw [← map_mul, ← hrel]
  have hwz : ∀ l, w.1 l = w.1 b'' * z.1 l := fun l => by
    show w.1 l = w.1 b'' * (gi * w.1 l)
    rw [← mul_assoc, mul_comm (w.1 b''), hgi, one_mul]
  have hBIdentity_4 : ∀ l, w'.1 l = w'.1 b'' * z.1 l := fun l => by
    show w'.1 l = w'.1 b'' * (gi * w.1 l)
    linear_combination (-(w'.1 b'') * gi) * hAevalRename l + (gi * w'.1 l) * hAevalRename b'' - (w'.1 l) * hgi
  obtain ⟨t₁, ht₁⟩ := subEqOfMul_2 hT σ hσ w z hwz
  obtain ⟨t₂, ht₂⟩ := subEqOfMul_2 hT σ hσ w' z hBIdentity_4
  let toSubringMembership : Fin t → Wˣ := fun j => Units.map (φ : V →* W) (mvPolynomialInProof_9 j)
  have hsWImpl : σ b W w - σ b' W w' = E.submoduleLeSum (.ofMul toSubringMembership) := by
    have h : σ b W w - σ b' W w' = E.map φ (E.submoduleLeSum (.ofMul mvPolynomialInProof_9)) := by
      rw [← hsvImpl, map_sub, hmapImpl b V W φ nodeInProof w (fun l => rfl), hmapImpl b' V W φ eisensteinSeriesUpperHalfPlane w' (fun l => rfl)]
    rw [h, E.carrierInProof_6]
  have ht : t₁ = toSubringMembership * t₂ := by
    apply Additive.ofMul.injective
    apply E.hInjectiveIdentity
    rw [← ht₁, ofMul_mul, map_add, ← hsWImpl, ← ht₂, sub_add_sub_cancel]
  have hzeroImpl : algebraMap V W (aeval nodeInProof.1 (A b b'' ε) - nodeInProof.1 b' ^ N₁ * aeval eisensteinSeriesUpperHalfPlane.1 (A b' b'' ε) * secInProof mvPolynomialInProof_9 ε)
      = 0 := by
    have e1 := hA b b'' ε W w z hwz t₁ ht₁
    have e2 := hA b' b'' ε W w' z hBIdentity_4 t₂ ht₂
    have e4 : φ (secInProof mvPolynomialInProof_9 ε) = secInProof toSubringMembership ε := (unitsIdentity_3 (φ : V →+* W) mvPolynomialInProof_9 ε).symm
    change φ _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, comp_aeval_apply, comp_aeval_apply, e4]
    change aeval w.1 _ - w.1 b' ^ N₁ * aeval w'.1 _ * _ = 0
    rw [e1, e2, ht, mulIdentity_429, hAevalRename b'']
    ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (nodeInProof.1 b'')) W _).1 hzeroImpl
  refine ⟨m, fun R _ _ x x' hxx' s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x x' hxx'
  have hx : x.1 = fun l => ψ (nodeInProof.1 l) := funext fun l => (hψ l).1.symm
  have hx' : x'.1 = fun l => ψ (eisensteinSeriesUpperHalfPlane.1 l) := funext fun l => (hψ l).2.symm
  have h := congrArg ψ hm
  rw [map_zero] at h
  simp only [map_mul, map_sub, map_pow, comp_aeval_apply] at h
  rw [ofMulHsEq σ hmapImpl ψ nodeInProof eisensteinSeriesUpperHalfPlane x x' (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) mvPolynomialInProof_9 s hsvImpl hs ε, hx, hx']
  exact h

end Universal

variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

theorem univSup_10 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hE : E.PrimeWittVectorCondition_13) : Nonempty E.ModelDerivationCondition := by
  choose σ hσ hmapImpl using hE
  choose n A hA using fun b c ε => mvPolynomialIdentity_29 hT σ hσ hmapImpl b c ε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ b c ε, n b c ε ≤ N₁ :=
    ⟨Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) => n q.1 q.2.1 q.2.2,
      fun b c ε => Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        n q.1 q.2.1 q.2.2) (Finset.mem_univ (b, c, ε))⟩
  obtain ⟨A', hA', hMatrixNeHA_2⟩ : ∃ A' : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k,
      (∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : ChartAlgebraMapCondition ρ b R) (y : ChartAlgebraMapCondition ρ c R),
        (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.submoduleLeSum (.ofMul s) →
        aeval x.1 (A' b c ε) = x.1 c ^ N₁ * secInProof s ε) ∧ ∀ b c, A' b c none = X c ^ N₁ := by
    refine ⟨fun b c ε => ε.elim (X c ^ N₁) fun e => X c ^ (N₁ - n b c (some e)) * A b c (some e),
      fun b c ε R _ _ x y hxy s hs => ?_, fun b c => rfl⟩
    rcases ε with _ | e
    · simp
    · show aeval x.1 (X c ^ (N₁ - n b c (some e)) * A b c (some e)) = _
      rw [map_mul, map_pow, aeval_X, hA b c (some e) R x y hxy s hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hN₁ b c (some e))]
  choose m hm using fun b b' b'' ε => subEqOfMul hT σ hσ hmapImpl N₁ A' hA' b b' b'' ε
  obtain ⟨M, hM, monicInProof_38⟩ : ∃ M, M ≠ 0 ∧ ∀ b b' b'' ε, m b b' b'' ε ≤ M :=
    ⟨(Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
      m q.1 q.2.1 q.2.2.1 q.2.2.2) + 1, Nat.succ_ne_zero _, fun b b' b'' ε =>
      (Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        m q.1 q.2.1 q.2.2.1 q.2.2.2) (Finset.mem_univ (b, b', b'', ε))).trans (Nat.le_succ _)⟩
  refine ⟨{
    sec := σ
    relativeInequalityAtProj := hσ
    hSecEqC := hmapImpl
    N := N₁ + M
    H := fun b c ε => X c ^ M * A' b c ε
    hMvPolynomialIdentity := fun b c => ?_
    relativeInequalityAt_5 := ?_
    finiteIndexInProof_4 := ?_
    relativeInequalityAt_14 := ?_ }⟩
  · rw [hMatrixNeHA_2, ← pow_add, Nat.add_comm M N₁]
  · intro b R _ _ Q x hx ε
    have hxx : ∀ l, x l = x b * x l := fun l => by rw [(T.relativeInequalityAtIff hx).1, one_mul]
    obtain ⟨s, hs⟩ := subEqOfMul_2 hT σ hσ ⟨x, T.relativeInequalityAtIff hx⟩ ⟨x, T.relativeInequalityAtIff hx⟩ hxx
    have hs1 : s = 1 := by
      apply Additive.ofMul.injective
      apply E.hInjectiveIdentity
      rw [← hs, sub_self, ofMul_one, map_zero]
    have e := hA' b b ε R ⟨x, T.relativeInequalityAtIff hx⟩ ⟨x, T.relativeInequalityAtIff hx⟩ hxx s hs
    dsimp only at e
    rw [map_mul, map_pow, aeval_X, e, hs1, oneIdentity_470, (T.relativeInequalityAtIff hx).1]
    simp
  · intro b b' R _ _ Q x x' hx hx' s hs b'' ε
    have hxx : ∀ l, x l = x b' * x' l := fun l => congrFun (T.hXIdentity hx hx') l
    have e := hm b b' b'' ε R ⟨x, T.relativeInequalityAtIff hx⟩ ⟨x', T.relativeInequalityAtIff hx'⟩ hxx s hs
    dsimp only at e
    have e' : x b'' ^ M * (aeval x (A' b b'' ε) - x b' ^ N₁ * aeval x' (A' b' b'' ε) * secInProof s ε) = 0 := by
      rw [← Nat.sub_add_cancel (monicInProof_38 b b' b'' ε), pow_add, mul_assoc, e, mul_zero]
    simp only [map_mul, map_pow, aeval_X]
    rw [hxx b''] at e' ⊢
    linear_combination e'
  · intro b c L _ _ Q x hx hc ε
    simp only [map_mul, map_pow, aeval_X, hc, zero_pow hM, zero_mul]

end GroupMapIdProjData
end Corollaries.LogCotangent
