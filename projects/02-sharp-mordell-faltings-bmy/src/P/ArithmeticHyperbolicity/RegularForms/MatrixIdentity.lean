import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace equationsImplicit

open MvPolynomial Arithmetic.V.SchemeSetting

section Analysis

variable {N : ℕ}

def pderivEqTotalDegree (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem evalIdentity_364 (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    pderivEqTotalDegree P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [pderivEqTotalDegree]

theorem hasFDerivAtGtMvPolynomial (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (pderivEqTotalDegree P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : pderivEqTotalDegree (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [evalIdentity_364]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : pderivEqTotalDegree (p + q) y = pderivEqTotalDegree p y + pderivEqTotalDegree q y := ContinuousLinearMap.ext fun v => by
      simp [evalIdentity_364, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : pderivEqTotalDegree (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • pderivEqTotalDegree p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [evalIdentity_364, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem contDiffGtEval (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem fderivEqEvalEval {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem surjectiveInProof_51 {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def matrixIdentity_3 (X : Model L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem aevalEqAlgebraMap_3 {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem aevalIdentity_42 {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : Model L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.chartImpl b)}
  {ev : detLog q →ₐ[L] L}

theorem algebraMapInProof_84 (c : L) : FramesCondition X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem matrixIdentity_963 (hb : y b = 1) (l : Fin (X.M + 1)) : FramesCondition X (matrixIdentity_3 X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [matrixIdentity_3], by simp [hb]⟩

section subringInProof_10

variable (logHeightLeFinrank : ∀ r v, FramesCondition X r y v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v)
include logHeightLeFinrank

theorem vIdentity_71 {r : K} {v v' : L} (h1 : FramesCondition X r y v) (h2 : FramesCondition X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (logHeightLeFinrank r v).1 h1
  obtain ⟨_, e2⟩ := (logHeightLeFinrank r v').1 h2
  exact e1.symm.trans e2

theorem addMemMapAdd {r s : K} {a c : L} (h1 : FramesCondition X r y a) (h2 : FramesCondition X s y c) :
    FramesCondition X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (logHeightLeFinrank r a).1 h1
  obtain ⟨prodEqMul, e2⟩ := (logHeightLeFinrank s c).1 h2
  exact (logHeightLeFinrank _ _).2 ⟨add_mem m1 prodEqMul, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem mulMemMapMul {r s : K} {a c : L} (h1 : FramesCondition X r y a) (h2 : FramesCondition X s y c) :
    FramesCondition X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (logHeightLeFinrank r a).1 h1
  obtain ⟨prodEqMul, e2⟩ := (logHeightLeFinrank s c).1 h2
  exact (logHeightLeFinrank _ _).2 ⟨mul_mem m1 prodEqMul, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem sumMembership_74 {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, FramesCondition X (f i) y (g i)) : FramesCondition X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraMapInProof_84 (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact addMemMapAdd logHeightLeFinrank (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem aevalMatrixIdentity (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    FramesCondition X (aeval (matrixIdentity_3 X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using algebraMapInProof_84 (X := X) (y := y) a
  next p q hp hq => simpa using addMemMapAdd logHeightLeFinrank hp hq
  next p k hp => simpa using mulMemMapMul logHeightLeFinrank hp (matrixIdentity_963 hb k)

end subringInProof_10

end Values

end equationsImplicit

theorem equationsImplicit : ConeConditionCondition_2 := by
  intro equations implicit dualInProof_4 implicitInProof_2 K _ _ X n b y D z T htrImpl hLogHeight hy hyb hSpanGtWithLp hz hDx hT
  obtain ⟨s, r, G, hdim, hhom, hpts, hloc⟩ := equations K X n htrImpl hLogHeight
  obtain ⟨μ, hind, h, hh, hspanImpl⟩ := hloc y hy
  simp only [FramesCondition] at hz hDx hT
  choose evalIff_4 ContainsSpecialLinearPrimeCondition PowLePowRightOneLeTwoCondition ez mvPolynomialEval_42 cardFinset evalIff_77 hzeq hValuationEqOne_3 using hz
  choose submoduleZMod_60 ContainsSpecialLinearCardCondition_3 HD eD mDifferentiableAt hTotalDegreeEqBy submoduleZMod_151 hDeq rationalInProof_3 using hDx
  choose hValuationIdentity_15 GT AffineHeightInlIdentityCondition eT hGT hHT isOpenIInterOfFinite hTeqImpl hvT using hT
  let submoduleInProof_24 : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (PowLePowRightOneLeTwoCondition i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (AffineHeightInlIdentityCondition t.1 t.2) ≠ 0}
  have hPolynomialGtAlgebraMap : IsOpen submoduleInProof_24 := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [submoduleInProof_24, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have hSubmoduleIdentity_117 : y ∈ submoduleInProof_24 := ⟨hh, evalIff_77, submoduleZMod_151, fun t => isOpenIInterOfFinite t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (ContainsSpecialLinearPrimeCondition j) / MvPolynomial.eval y' (PowLePowRightOneLeTwoCondition j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => equationsImplicit.pderivEqTotalDegree (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using equationsImplicit.hasFDerivAtGtMvPolynomial (G (μ a)) y'
  have hContDiffEqBy : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using equationsImplicit.contDiffGtEval (G (μ a))
  have hContDiffOnEqContDiffOnPi : ContDiffOn ℂ 1 ζ submoduleInProof_24 := contDiffOn_pi.2 fun j =>
    (equationsImplicit.contDiffGtEval (ContainsSpecialLinearPrimeCondition j)).contDiffOn.div
      (equationsImplicit.contDiffGtEval (PowLePowRightOneLeTwoCondition j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have hptImpl : ∀ y' ∈ submoduleInProof_24, F y' = 0 → AdditiveToMulCondition X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (hpts y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (hspanImpl j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ submoduleInProof_24, AdditiveToMulCondition X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, FramesCondition X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' hpt' hb' i
    obtain ⟨q, ev, -, logHeightLeFinrank⟩ := dualInProof_4 ℂ K X y' b hpt' (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * equationsImplicit.matrixIdentity_3 X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have evalEqNatDegree : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (equationsImplicit.matrixIdentity_3 X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact equationsImplicit.aevalEqAlgebraMap_3 hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (ContainsSpecialLinearCardCondition_3 i l) / MvPolynomial.eval y' (HD i l)
    have hvImpl : ∀ l, FramesCondition X (D i (equationsImplicit.matrixIdentity_3 X b l)) y' (v l) := fun l =>
      ⟨ContainsSpecialLinearCardCondition_3 i l, HD i l, eD i l, mDifferentiableAt i l, hTotalDegreeEqBy i l, by simpa using hy'.2.2.1 i l, hDeq i l,
        by simp [v]⟩
    have aevalEqEvalEval := equationsImplicit.aevalMatrixIdentity logHeightLeFinrank hb'
    have hchain : ∀ P, FramesCondition X (D i (MvPolynomial.aeval (equationsImplicit.matrixIdentity_3 X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [equationsImplicit.aevalIdentity_42]
      exact equationsImplicit.sumMembership_74 logHeightLeFinrank _ _ _ fun l _ =>
        equationsImplicit.mulMemMapMul logHeightLeFinrank (aevalEqEvalEval _) (hvImpl l)
    have hzeroImpl : FramesCondition X (0 : K) y' 0 := by
      simpa using equationsImplicit.algebraMapInProof_84 (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (implicitInProof_2 K X).1 _ e he fun y'' hBaseChangeEqAdd => by
        simpa using ((hpts y'').1 hBaseChangeEqAdd).2 (μ a)
      have h1 : MvPolynomial.aeval (equationsImplicit.matrixIdentity_3 X b) (G (μ a)) = 0 := by
        rw [evalEqNatDegree _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact equationsImplicit.vIdentity_71 logHeightLeFinrank this hzeroImpl
    have hvb : v b = 0 := by
      have : equationsImplicit.matrixIdentity_3 X b b = 1 := div_self (X.x_ne b)
      have h2 := hvImpl b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact equationsImplicit.vIdentity_71 logHeightLeFinrank h2 hzeroImpl
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (PowLePowRightOneLeTwoCondition j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (PowLePowRightOneLeTwoCondition j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (ContainsSpecialLinearPrimeCondition j)) * v l := by
      intro j
      have hzvImpl : FramesCondition X (z j) y' (ζ y' j) :=
        ⟨ContainsSpecialLinearPrimeCondition j, PowLePowRightOneLeTwoCondition j, ez j, mvPolynomialEval_42 j, cardFinset j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have hAlgebraMapDistinct : MvPolynomial.aeval (equationsImplicit.matrixIdentity_3 X b) (PowLePowRightOneLeTwoCondition j) ≠ 0 := fun h0 =>
        hy'.2.1 j (equationsImplicit.vIdentity_71 logHeightLeFinrank (aevalEqEvalEval (PowLePowRightOneLeTwoCondition j)) (h0 ▸ hzeroImpl))
      have heq : z j * MvPolynomial.aeval (equationsImplicit.matrixIdentity_3 X b) (PowLePowRightOneLeTwoCondition j) =
          MvPolynomial.aeval (equationsImplicit.matrixIdentity_3 X b) (ContainsSpecialLinearPrimeCondition j) := by
        rw [hzeq j, evalEqNatDegree _ _ (mvPolynomialEval_42 j), evalEqNatDegree _ _ (cardFinset j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ hAlgebraMapDistinct]
      have hδ : FramesCondition X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [hSpanGtWithLp.1 i j]
        split_ifs
        · simpa using equationsImplicit.algebraMapInProof_84 (X := X) (y := y') (1 : ℂ)
        · exact hzeroImpl
      have hL := equationsImplicit.addMemMapAdd logHeightLeFinrank (equationsImplicit.mulMemMapMul logHeightLeFinrank hzvImpl (hchain (PowLePowRightOneLeTwoCondition j)))
        (equationsImplicit.mulMemMapMul logHeightLeFinrank (aevalEqEvalEval (PowLePowRightOneLeTwoCondition j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := equationsImplicit.vIdentity_71 logHeightLeFinrank hL (hchain (ContainsSpecialLinearPrimeCondition j))
      linear_combination this
    refine ⟨v, ?_, ?_, hvImpl⟩
    · have hDifferentiableAtEqDifferentiable_3 : DifferentiableAt ℂ F y' := hContDiffEqBy.differentiable one_ne_zero y'
      funext k
      rw [equationsImplicit.fderivEqEvalEval hDifferentiableAtEqDifferentiable_3]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [equationsImplicit.evalIdentity_364] using ha a
    · have tgInProof : DifferentiableAt ℂ ζ y' :=
        (hContDiffOnEqContDiffOnPi.differentiableOn one_ne_zero).differentiableAt (hPolynomialGtAlgebraMap.mem_nhds hy')
      funext j
      rw [equationsImplicit.fderivEqEvalEval tgInProof]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 tgInProof j).hasFDerivAt
      have h1 := hd.mul (equationsImplicit.hasFDerivAtGtMvPolynomial (PowLePowRightOneLeTwoCondition j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (ContainsSpecialLinearPrimeCondition j))
          (ζ y' j • equationsImplicit.pderivEqTotalDegree (PowLePowRightOneLeTwoCondition j) y' +
            MvPolynomial.eval y' (PowLePowRightOneLeTwoCondition j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hPolynomialGtAlgebraMap.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (equationsImplicit.hasFDerivAtGtMvPolynomial (ContainsSpecialLinearPrimeCondition j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        equationsImplicit.evalIdentity_364] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (PowLePowRightOneLeTwoCondition j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply equationsImplicit.surjectiveInProof_51
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [equationsImplicit.fderivEqEvalEval (hContDiffEqBy.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [equationsImplicit.evalIdentity_364, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((hpts y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, hyWImpl, hHprop, hψ, carrierInProof_18, hprop⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y submoduleInProof_24 (by omega) hPolynomialGtAlgebraMap hSubmoduleIdentity_117 hContDiffEqBy.contDiffOn hContDiffOnEqContDiffOnPi hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y hSubmoduleIdentity_117 hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, AdditiveToMulCondition X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨hptImpl _ (hHprop (hprop w hw).1) (hprop w hw).2.1, ((hF0 _).1 (hprop w hw).2.1).1, (hprop w hw).1⟩
  refine ⟨U, W, ψ, ⟨hSpanGtWithLp, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, hyWImpl, ?_⟩
  · intro y' hptHb hpt' hb'
    exact carrierInProof_18 y' hptHb ((hF0 y').2 ⟨hb', fun a => ((hpts y').1 hpt').2 _⟩)
  · intro C smoothCurve_4 hC
    have hsetImpl : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨hwUImpl, hwCImpl⟩
        exact ⟨ψ w, ⟨hwCImpl, (hprop w hwUImpl).2.1⟩, (hprop w hwUImpl).2.2.1⟩
      · rintro ⟨y', ⟨hIrreducibleComponentEqMem, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := carrierInProof_18 y' (smoothCurve_4 hIrreducibleComponentEqMem) hF
        rw [(hprop w hw).2.2.1]
        exact ⟨hw, hIrreducibleComponentEqMem⟩
    rw [hsetImpl]
    exact (hC.inter_right (isClosed_eq hContDiffEqBy.continuous continuous_const)).image_of_continuousOn
      (hContDiffOnEqContDiffOnPi.continuousOn.mono fun y' hy' => hHprop (smoothCurve_4 hy'.1))
  · intro w hw i
    have h1 := congrFun (hprop w hw).2.2.1 i
    exact ⟨ContainsSpecialLinearPrimeCondition i, PowLePowRightOneLeTwoCondition i, ez i, mvPolynomialEval_42 i, cardFinset i, by simpa using (hHprop (hprop w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, hVolumeIdentity, hZModEqBy, hvImpl⟩ := key (ψ w) (hHprop (hprop w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(hprop w hw).2.2.2 (Pi.single i 1) v hVolumeIdentity hZModEqBy]
    exact hvImpl l
  · intro t ht w hw
    exact ⟨_, GT t ht, AffineHeightInlIdentityCondition t ht, eT t ht, hGT t ht, hHT t ht,
      by simpa using (hHprop (hprop w hw).1).2.2.2 ⟨t, ht⟩, hTeqImpl t ht, rfl⟩

end Arithmetic.RegularForms
