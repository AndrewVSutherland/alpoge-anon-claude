module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace PointCondition_3

private theorem sumBound_19 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem supportLeTotalDegree {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((sumBound_19 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem algOfSizeAeval {G : ℕ → ℕ} (hG : ValuationCondition G) (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : CardExceptionalCondition d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (hcVImpl : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, AlgOfSize d y (x l)) :
    AlgOfSize (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, hcVImpl α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have hvalImpl : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have htermImpl : ∀ α ∈ c.support,
      Bounded (1 + m * d) (X (Sum.inr ⟨c.coeff α, hcVImpl α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (boundedDegreeMvPolynomial (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, hcVImpl α⟩)).mul
      (Bounded.inlMemInr (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (boundedDegreeMvPolynomial_8 _ _).mono (((sumBound_19 _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : Bounded (1 + m * d + c.support.card) A₀ := Bounded.mprInProof _ _ htermImpl
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := supportLeTotalDegree c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.valuationStrictBound_2 d
  have h2 : m ≤ G^[1] d := hm.trans (hG.bLePow 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.derivIdealSheafIterate_pow_le h1 h2
  have h4 : m * d ≤ G^[2] d := hG.mulLeMax h2 (hG.bLePow 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.add_memInProof h3 h4
  have h6Impl : 1 ≤ G^[3] d := by have := hG.addLeMax 3 d; omega
  have h8Impl : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.add_memInProof h5 h6Impl
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, AlgOfSize (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.bLePow 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.bLePow 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : QuotOfSize (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, boundedDegreeMvPolynomial_2 _, by simp, by rw [map_one, one_mul, hvalImpl]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end PointCondition_3

open PointCondition_3 in
theorem valuationConditionHaveI : PointConditionCondition_12 := by
  intro G G' hJImpl hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b hMulEqLtOfLtOfLe_2 hyqImpl polynomialCondition_13 hbs hSupportMatrixEqBy_2
  classical
  have hG : ValuationCondition G := hJImpl.1
  have hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨b0Impl, hb0Impl⟩ : ∃ b0Impl, aeval w (q b0Impl) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hyqImpl.lamNeZero (by ext l; simpa using h l)
  have hqW : aeval W (q b0Impl) ≠ 0 := fun h => hb0Impl (hgen.1 _ h)
  have hValueNeZero_17 : ξ b0Impl ≠ 0 := LogForms.Point.Specialises.lamNeZero (E := S.E) hSupportMatrixEqBy_2 hP.2.1 hyqImpl hb0Impl
  obtain ⟨finiteIndexInProof, hAevalIffEval⟩ : ∃ finiteIndexInProof : Fin (S.r + 1) → K, finiteIndexInProof = (ξ b0Impl)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', existsCongr⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q b0Impl))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q b0Impl))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have hSmulIdentity_4 : P.SrcCompatAevalIffTgtData finiteIndexInProof := hAevalIffEval ▸ hP.2.1.smul (inv_ne_zero hValueNeZero_17)
  have hByIdentity_492 : η.SrcCompatAevalIffTgtData η' := by
    rw [existsCongr]
    exact hMulEqLtOfLtOfLe_2.smul (inv_ne_zero hqW)
  have hyy' : y.SrcCompatAevalIffTgtData y' := by
    rw [hy']
    exact hyqImpl.smul (inv_ne_zero hb0Impl)
  have hSmulApplyIdentity : finiteIndexInProof b0Impl = 1 := by rw [hAevalIffEval, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hValueNeZero_17]
  have hInvMulCancelIdentity : η' b0Impl = 1 := by rw [existsCongr]; exact inv_mul_cancel₀ hqW
  have hHyIdentity_2 : y' b0Impl = 1 := by rw [hy']; exact inv_mul_cancel₀ hb0Impl
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.algebraicIndependentIff _).1 hP.2.2.1
  have hAlgOfSizeEqBy_16 : ∀ l, AlgOfSize (G g) (fun t : T => ξ t) (finiteIndexInProof l) := by
    intro l
    have := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 hR hyT ξ hP.2.2.2 (a := X l) (b := X b0Impl) ((boundedDegreeMvPolynomial l).mono hg1)
      ((boundedDegreeMvPolynomial b0Impl).mono hg1) (by simpa using hValueNeZero_17)
    simpa [hAevalIffEval, div_eq_inv_mul] using this
  have isPreconnectedInProof_12 : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.add_memInProof (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using isPreconnectedInProof_12)
    simpa using this
  obtain ⟨V, s, hV, -, hDegreeIdentity, hCutEqMin⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) finiteIndexInProof hcard hP.2.2.1 hAlgOfSizeEqBy_16
  have hysImpl : ∀ c ∈ s, aeval y' c = 0 :=
    (hCutEqMin S.E y').2 ((LogForms.Point.aevalEqZero_5 (E := S.E) hSmulIdentity_4 hyy' hSmulApplyIdentity hHyIdentity_2).1 hSupportMatrixEqBy_2)
  refine (LogForms.Point.aevalEqZero_5 (E := S.E) hSmulIdentity_4 hByIdentity_492 hSmulApplyIdentity hInvMulCancelIdentity).2 ((hCutEqMin Ω η').1 fun c hc => ?_)
  have hWT : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraicIndependentIff _).1 hind
  obtain ⟨u, -, hubImpl⟩ := polynomialCondition_13.existsAlgebraMapRange hByIdentity_492
  have hMulIdentity_276 : u * b b0Impl = 1 := by
    have := congrFun hubImpl b0Impl
    rw [hInvMulCancelIdentity, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hDivNeZeroDistinct_3 : b b0Impl ≠ 0 := right_ne_zero_of_mul_eq_one hMulIdentity_276
  have hAlgOfSizeEqBy_45 : ∀ l, AlgOfSize (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 hR hWT b hbs (a := X l) (b := X b0Impl) ((boundedDegreeMvPolynomial l).mono hg1)
      ((boundedDegreeMvPolynomial b0Impl).mono hg1) (by simpa using hDivNeZeroDistinct_3)
    rw [congrFun hubImpl l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left hMulIdentity_276, ← div_eq_inv_mul]
    simpa using this.mono (hG.bLePow 1 (G g))
  have hsize := algOfSizeAeval hG hR hWT (d := G^[2] g) (hr.trans (hG.bLePow 2 g))
    (V := V) hV c (hDegreeIdentity c hc).1 (hDegreeIdentity c hc).2 η' hAlgOfSizeEqBy_45
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.powLeJump_2 (by have := hG.addLeMax 99 g; omega)).trans (by simpa using hJImpl.2 g)
  have logHeightLeFinrank : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := aevalNeZero_28 (E := S.E) (hgen.1.elimGt_29 (q b0Impl) hb0Impl)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [logHeightLeFinrank, ← existsCongr]; exact hsize) (by rw [logHeightLeFinrank, ← existsCongr]; exact h0)
  exact key (by rw [logHeightLeFinrank, ← hy']; exact hysImpl c hc)

end Corollaries.LogCotangent
