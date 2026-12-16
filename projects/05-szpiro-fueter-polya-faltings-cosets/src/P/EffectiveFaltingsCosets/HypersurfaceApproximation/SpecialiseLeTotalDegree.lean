module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.TrdegBound
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_6
open NumberField MvPolynomial Arithmetic.V.EffectiveForm GeneratedCotangent

theorem aevalIdentity_37 {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) (u : Fin (r + 1) → R) :
    aeval u (specialise θ p) = aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k R θ) u) p := by
  induction p using MvPolynomial.induction_on with
  | C m => simp [specialise]
  | add p p' hp hp' => simp only [specialise, map_add] at hp hp' ⊢; rw [hp, hp']
  | mul_X p v hp =>
    simp only [specialise, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem aevalIdentity_136 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {n : Type} (u : n → K)
    (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial n ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (fun l => z.val (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    have hm : ((m : ℤ) : K) ∈ z.A := intCast_mem z.A m
    have e1 : aeval u (C m : MvPolynomial n ℤ) = (m : K) := by simp
    have e2 : aeval (fun l => z.val (u l)) (C m : MvPolynomial n ℤ) = (m : F) := by simp
    rw [e1, e2]
    refine ⟨hm, ?_⟩
    simp only [Arithmetic.V.PointImpl.val, dif_pos hm]
    have : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, SubgroupOfCondition_3.addNePadicValRat z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hu l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, SubgroupOfCondition_3.algebraMapInProof_2 z hp.1 (hu l), hp.2]

theorem genEqTop_5 {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {r : ℕ} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) = ⊤ := by
  set S := gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) with hS
  have hAlgebraMapEqIntermediateField : algebraMap k K θ ∈ S := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
  have hIntermediateFieldIdentity_5 : ∀ l, ξ l ∈ S := fun l => IntermediateField.subset_adjoin ℚ _ ⟨some l, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hAlgebraMapEqIntermediateField
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
  let adjoinFiniteDimensional : IntermediateField k K :=
    { S.toSubfield with algebraMap_mem' := hk }
  have hle : IntermediateField.adjoin k (Set.range ξ) ≤ adjoinFiniteDimensional :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact hIntermediateFieldIdentity_5 l)
  rw [hξ] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

variable {k : Type} [Field k] {r : ℕ} {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

theorem mvPolynomialIdentity_10 [CharZero k] {G : ℕ → ℕ} (ihxInProof_2 : FamGenCondition_3 G) {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {K : Type} [Field K] [CharZero K] [Algebra k K] {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) {τ : Type} [Fintype τ] (y : τ → K)
    (hy : AlgebraicIndependent ℚ y) (n : ℕ) (hcard : Fintype.card τ ≤ n) (hr : r + 2 ≤ n)
    (algOfSizeAlgebraMap_3 : AlgOfSize n y (algebraMap k K θ)) (hPowEqOne_5 : ∀ l, AlgOfSize n y (ξ l)) :
    ∃ h : MvPolynomial (Option (Fin (r + 1))) ℤ, Bounded (G n) h ∧
      aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) h ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (x : Fin (r + 1) → F),
        (∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0) →
        aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 →
        ∃ aevalIdentityAeval : Arithmetic.V.PointImpl K F, TendstoHeightPushCondition n y aevalIdentityAeval ∧ aevalIdentityAeval.val (algebraMap k K θ) = algebraMap k F θ ∧
          ∀ l, aevalIdentityAeval.val (ξ l) = x l := by
  classical
  let E : FieldCharZeroCharZeroQuotData := ⟨K, τ, y, hy⟩
  let w : Option (Fin (r + 1)) → K := fun v => v.elim (algebraMap k K θ) ξ
  have finInfLeD : E.FamImpl n w := by
    refine ⟨hcard, by simp [hr], fun v => ?_⟩
    cases v with
    | none => exact algOfSizeAlgebraMap_3
    | some l => exact hPowEqOne_5 l
  obtain ⟨h, hh, hw0, hptImpl⟩ := ihxInProof_2 E n (Option (Fin (r + 1))) w finInfLeD (genEqTop_5 hθ hξ)
  refine ⟨h, hh, hw0, fun F _ _ x hspec hx => ?_⟩
  have hspImpl : Specialises w (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) := by
    intro f hf
    rw [← aevalIdentity_37] at hf ⊢
    exact hspec _ hf
  obtain ⟨aevalIdentityAeval, hD, hvImpl⟩ := hptImpl F _ hspImpl hx
  exact ⟨aevalIdentityAeval, hD, hvImpl none, fun l => hvImpl (some l)⟩

section sizes
open MvPolynomial

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 hg hP

theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

theorem algOfSize {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree hg hb, he⟩

theorem renameElimGt {k : Type} [Field k] {r : ℕ} {g : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k}
    (hp : Sized g θ p) : MvPolynomialBoundedDegreeCondition_7 g (fun _ : Unit => θ) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨rename (fun v : Option (Fin (r + 1)) => v.elim (Sum.inl ()) Sum.inr) q,
    (boundedDegree_2 _ _ g g q 0).2.2.2.2.2.2.2.2.2.1 hq _, ?_⟩
  rw [aeval_rename]
  unfold specialise
  exact congrArg (fun f => aeval f q) (funext fun v => by cases v <;> rfl)

theorem boundedDegree_56 {γ k : Type} [Field k] {r : ℕ} {g g' : ℕ} {c : γ → k} {p : MvPolynomial (Fin (r + 1)) k}
    (hg : g ≤ g') (hp : MvPolynomialBoundedDegreeCondition_7 g c p) : MvPolynomialBoundedDegreeCondition_7 g' c p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, boundedDegree hg hq, he⟩

theorem monoHp {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {g g' : ℕ} {c : γ → k} {U : Finset γ}
    {T : Finset (Fin (r + 1))} (hΦ : Φ.GenCardCondition g c U T) (hg : g ≤ g') : Φ.GenCardCondition g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ := hΦ
  refine ⟨h1, h2.trans hg, fun a b l => ?_, h4, h5, fun j => algOfSize hg (h6Impl j), fun l =>
    ⟨algOfSize hg (h7 l).1, fun i => algOfSize hg ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, he⟩ := h3 a b l
  exact ⟨q, boundedDegree hg hq, he⟩

theorem boundedDegree_44 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {g g' : ℕ} {θ : k} (h : IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    (hg : g ≤ g') : IntermediateFieldAdjoinCondition_2 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  refine ⟨h1, ⟨μ, hμ, boundedDegree hg arithmeticEffectiveForm_60, hHbasis_15⟩, h3.trans hg, h4.trans hg, h5.trans hg, h6Impl.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, he⟩ := h7 i
    exact ⟨q, boundedDegree hg hq, he⟩
  · obtain ⟨q, hq, he⟩ := h8Impl a b l
    exact ⟨q, boundedDegree hg hq, he⟩

theorem algOfSizeAlgebraMap_2 {k K τ : Type} [Field k] [Field K] [Algebra k K] {θ : k} {g : ℕ}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded g μ ∧ aeval (fun _ => θ) μ = 0) (y : τ → K) :
    AlgOfSize g y (algebraMap k K θ) := by
  obtain ⟨μ, hμ, hb, he⟩ := hμ
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, ?_, (boundedDegree_2 _ _ g g μ 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact fun h0 => hμ (rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero]))
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap k K θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        fun _ => algebraMap k K θ := rfl
    rw [this]
    have h2 := congrArg (algebraMap k K) he
    rw [map_zero, ← aeval_algebraMap_apply] at h2
    exact h2

theorem aevalIdentity_208 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (z : Arithmetic.V.PointImpl K F) {θ : k} (hθ : algebraMap k K θ ∈ z.A) (algebraMapInProof_168 : z.val (algebraMap k K θ) = algebraMap k F θ)
    {r : ℕ} (u : Fin (r + 1) → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval u (specialise θ p) ∈ z.A ∧ z.val (aeval u (specialise θ p)) = aeval (fun l => z.val (u l)) (specialise θ p) := by
  rw [aevalIdentity_37, aevalIdentity_37]
  obtain ⟨h1, h2⟩ := aevalIdentity_136 z (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) u)
    (fun v => by cases v with | none => exact hθ | some l => exact hu l) p
  refine ⟨h1, ?_⟩
  rw [h2]
  refine congrArg (fun f => aeval f p) (funext fun v => ?_)
  cases v with
  | none => exact algebraMapInProof_168
  | some l => rfl

theorem specialiseLeTotalDegree {k : Type} [Field k] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) : (specialise θ p).totalDegree ≤ p.totalDegree := by
  classical
  unfold specialise
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) fun i _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree hd)
  have h1 : (Option.elim i (C θ) X : MvPolynomial (Fin (r + 1)) k).totalDegree ≤ 1 := by
    cases i with
    | none => simp
    | some l => exact (totalDegree_X l).le
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ h1
    _ = d i := mul_one _

end sizes

end Corollaries.LogCotangent.GCondition_6
