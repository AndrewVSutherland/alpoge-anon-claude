import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ZSpanDifferentiablePi
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Subring
import P.EffectiveAbelianVarieties.ComplexUniformization.AnalyticOnNhdGtSum
set_option autoImplicit false

open MvPolynomial
namespace CanonicalHeights.P.NsmulMemCondTheory
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {sumSubtypeAddSumSubtype : (Fin g → ℂ) → I' → ℂ}
theorem analyticAtGtPolynomial (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := ThetaCharacteristics.K.differentiableOnContDiffOn isOpen_univ h.continuous.continuousOn fun u _ t => aevalNeIdeal h u t
theorem evalEqZero {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (weierstrassPIdentity : ComplexTori.T.PeriodPairMatrixPrimData Λ) (le : Λ ≤ Λ') (idealInProof_2 : ComplexTori.T.NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : ComplexTori.T.AddSubgroupMatrixWIdentityData Λ H ϑ) (t' : ComplexTori.T.AddSubgroupMatrixWIdentityData Λ H' sumSubtypeAddSumSubtype) (n0 : ∀ z, ϑ z ≠ 0) (hValueNeZero_40 : ∀ z, sumSubtypeAddSumSubtype z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (hValueNeZero_39 : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • sumSubtypeAddSumSubtype z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • sumSubtypeAddSumSubtype z := by
  obtain ⟨K, toXInProof, hK⟩ := existsValuationSubringAlgebraMap weierstrassPIdentity.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (idealInProof_2.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : ThetaCharacteristics.K.IsOpenIsOpenConnConnData (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticAtGtPolynomial idealInProof_2.diff, fun u _ _ => idealInProof_2.ne u, ⟨K, toXInProof, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, matrixIdentity_5, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l matrixIdentity_5⟩
    · obtain ⟨c, r⟩ := r ()
      exact idealInProof_2.imm u v c r
  obtain ⟨S, hS⟩ := ThetaCharacteristics.K.IsOpenIsOpenConnConnData.ringHomIff_2 (ι := fun _ : Bool => I ⊕ I') (f := fun b z => subMemSubmodule (ϑ z) (sumSubtypeAddSumSubtype z) b) co (fun b => analyticAtGtPolynomial (differentiableGt_3 t.diff t'.diff b))
    (fun u _ => valueNeZero_91 (n0 u) (hValueNeZero_40 u)) ⟨K, toXInProof, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, matrixIdentity_5, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.mapsToIdentity l matrixIdentity_5
      obtain ⟨χ', -, a'⟩ := t'.mapsToIdentity l matrixIdentity_5
      exact ⟨w, m, iffImpInl.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l matrixIdentity_5⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (subMemSubmodule p p') (valueNeZero_91 p0 hValueNeZero_39)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (subMemSubmodule (ϑ z) (sumSubtypeAddSumSubtype z)) (valueNeZero_91 (n0 z) (hValueNeZero_40 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, iffImpInl.1 hz⟩
end CanonicalHeights.P.NsmulMemCondTheory

open CanonicalHeights.P.NsmulMemCondTheory in
theorem CanonicalHeights.P.canonicalHeights_4 : CanonicalHeights.TypCondition := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all subIsSymm η hValuePos_3 η' allInProof_2
  obtain ⟨sumSubtypeAddSumSubtype, t', hValueNeZero_40, v'⟩ := subIsSymm.ex
  obtain ⟨n, Λ', f, le, idealInProof_2⟩ := B.continuousLinearMapProj
  have w : ∀ a (d d' : CanonicalHeights.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • sumSubtypeAddSumSubtype z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.gEqInl a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (hValueNeZero_40 z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := evalEqZero B.weierstrassPIdentity le idealInProof_2 t t' n0 hValueNeZero_40 (nz e hValuePos_3) (nz e allInProof_2) fun m hm => by
      obtain ⟨S, s1, s2⟩ := ThetaCharacteristics.K.evalEqZero_61 e m
      refine s1 _ fun P hP => evalEqZero_5 e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (CanonicalHeights.P.NsmulMemCondTheory.fderivIdentity (nz e hValuePos_3) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, evalIffAeval e hValuePos_3 p q, evalIffAeval e allInProof_2 p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (CanonicalHeights.P.NsmulMemCondTheory.aevalIdentity_16 B.weierstrassPIdentity.2) (mvPolynomialEqSubtype e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, tendstoGtAtTop, m⟩
    obtain ⟨b, submoduleInProof_8⟩ := B.tor x r tendstoGtAtTop m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem submoduleInProof_8 r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b submoduleInProof_8
    obtain ⟨c', p'⟩ := v' x b submoduleInProof_8
    show eval₂ e (Sum.elim (s • ϑ x) (s' • sumSubtypeAddSumSubtype x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact aevalEqPolynomial_2 e (fun c c' => hP b r c c' tendstoGtAtTop nb) _ _
