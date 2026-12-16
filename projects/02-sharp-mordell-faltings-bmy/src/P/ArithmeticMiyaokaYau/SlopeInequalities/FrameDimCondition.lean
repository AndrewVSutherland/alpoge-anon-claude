import P.ArithmeticMiyaokaYau.SlopeInequalities.FinrankFrameCondition
import P.ArithmeticMiyaokaYau.SlopeInequalities.CoreCondition2

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

def ExtBelowCondition : Prop := NumberFieldCondition_2 fun F _ _ _ => NumberFieldCondition_2 fun E _ _ _ => ∀ (P : FinitePlacePrimePrimeData F) (T : Ext E) (D : BelowInProof F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * dNotMemAdjoin (D.fin v) + χ * (P.hasDerivAtEqEta (D.fin v) - Real.log (D.fin v n)))) ∧
    T.disjointUnionImpl y ≤ finrank ℚ E * ((R.sum (fun l k => k * dNotMemAdjoin l) + χ * valuationLtOne_5 F) / finrank ℚ F + χ * Real.log n + a)

def FrameDimCondition_7 : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, NumberFieldCondition_6 fun F K _ _ _ _ _ _ C =>
  NumberFieldCondition_2 fun E _ _ _ => ∀ (Y : Frame AlgebraicClosureCarrier K) (n₀ n₁ s r : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), subalgebraInProof F ≤ subalgebraInProof E → finrank ℚ F ≤ d →
  genusImpl AlgebraicClosureCarrier K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → MatrixDerivationCondition C g n₀ n₁ N₀ Y b e A₀ →
  ZModInfFinAbsoluteValueData F b u η → DimSubmoduleCondition_2 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, IntegralCondition C Y g l J (R l)) →
  Submodule.span AlgebraicClosureCarrier (.range f) = Y.R m 0 → InfDetFinDimData C Y m f γ γ' → integralIdentity γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2) * valuationLtOne_5 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + valuationLtOne_5 F + 1))

theorem maxPlain (pl : NumberFieldPlaceCondition) (psImpl : ExtBelowCondition_2) : ExtBelowCondition := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, y1Impl, y2, hRLeY, maxInProof⟩ := psImpl F E P T D 0 n χ a hn hχ
  obtain ⟨z, z1Impl, z2Impl⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * dNotMemAdjoin (D.fin v))
  have s0 : (Function.support fun l => R l * dNotMemAdjoin l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have pairIdentity := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (pairIdentity.preimage' fun w _ => D.fibre w).subset fun v hvImpl => right_ne_zero_of_mul ((z2Impl v).symm.trans_ne hvImpl)
  have s1 := D.sumEqFinrank _ pairIdentity
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (y1Impl.union f1).subset (Function.support_add _ _), fun v => by simp [y2, z1Impl],
    fun v => by simp [hRLeY, z2Impl, mul_add, add_comm], ?_⟩
  simp only [Ext.disjointUnionImpl, Pi.add_apply, z1Impl, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at maxInProof ⊢
  rw [finsum_add_distrib y1Impl f1, ← add_assoc]
  simp only [z2Impl, s1]
  refine (add_le_add_left maxInProof _).trans_eq ?_
  rw [Finsupp.sum]
  ring

private theorem instConjActToConjAct {V m e IsAlgebraicSubringCondition tendstoGtCoeff ty Y c psumInProof_6 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : psumInProof_6 ≤ A) (h1 : e * (V - IsAlgebraicSubringCondition) ≤ tendstoGtCoeff) (h2 : tendstoGtCoeff ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + psumInProof_6 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (IsAlgebraicSubringCondition + m * (m - 1) / 2 * c) + B + t := by
  have b1Impl : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + psumInProof_6 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have b2Impl : m * (m - 1) / 2 * (Y + c + psumInProof_6 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have b3Impl := mul_le_mul_of_nonneg_left b2Impl he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem elimExtendHeight (pl : NumberFieldPlaceCondition) (finsuppAntidiagIffDegree : CoordsPoleUnitAbsoluteValueData) (ch : SpaceContinuousOnCondition) (st : FrameDimCondition) (left : ExtFrameCondition) (elimExtend : FinrankFrameCondition_2)
    (psum : ExtBelowCondition) : FrameDimCondition_7 := by
  intro g d N₀ J hg
  obtain ⟨expAevalIdentity, hLamMembership, hMulLeMulOfNonnegLeftIdentity_2⟩ := elimExtend d N₀ J
  choose HasDerivAtCondition pderivInProof_11 hFinrankIdentity using fun s => finsuppAntidiagIffDegree.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s := Finset.sum_nonneg fun s _ => pderivInProof_11 s
  refine ⟨expAevalIdentity * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨IsAlgebraicSubringCondition, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨IsAlgebraicSubringCondition + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη hsmImpl hmo algebraMapInProof_147
    hR hspImpl hno
  obtain ⟨rankOneInProof, depCondition_7⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ hsmImpl
  obtain ⟨P⟩ := pl.idealNeZero F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, scInProof_7⟩ := hMulLeMulOfNonnegLeftIdentity_2 F K n C hd P Y s r g n₀ n₁ b u η _ e R rankOneInProof hmo hgen hg h₀ h₁ hodd
    hsmImpl.rat.2 depCondition_7 hR
  obtain ⟨Z, hZImpl⟩ := algebraMapInProof_147 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f hspImpl)
  obtain ⟨E', _, _, _, hEE, hZE⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans hEE)
  choose ι hι using fun a : F => (hFE.trans hEE) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, hytImpl⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT hEE rankOneInProof
    (fun j => hspImpl ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := hsmImpl.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := hsmImpl.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have hPolynomialGtAlgebraMap : 0 ≤ W := hb0Impl.trans hW
  have x0 : 0 ≤ W + valuationLtOne_5 F + 1 := by positivity
  have x1 : 0 ≤ expAevalIdentity * (d * d + 1) * (W + valuationLtOne_5 F + 1) := by positivity
  have x2Impl := mul_nonneg hS x0
  have powBoundInProof_2 : 0 ≤ (2 * g - 2) * N₀ * (W + valuationLtOne_5 F + 1) := by positivity
  have hh : expAevalIdentity * (finrank ℚ F * (finrank ℚ F * W) + ht b + valuationLtOne_5 F + 1) ≤ η + (expAevalIdentity * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s + (2 * g - 2) * N₀) * (W + valuationLtOne_5 F + 1) := by
    have y1Impl : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (valuationLtOne_5 F + 1) := by positivity
    have hRLeY : expAevalIdentity * (finrank ℚ F * (finrank ℚ F * W) + ht b + valuationLtOne_5 F + 1) ≤ expAevalIdentity * ((d * d + 1) * (W + valuationLtOne_5 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hLamMembership
    nlinarith
  have key := hZImpl E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l hZE
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (hFinrankIdentity s F hd b r u η hη rankOneInProof.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine instConjActToConjAct hE (by exact_mod_cast hm) (psumInProof_6 := (2 * g - 2) * N₀) hη ?_ hlt key (hytImpl.trans (le_of_eq (by ring)))
    have : 0 ≤ expAevalIdentity * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' AlgebraicClosureCarrier).mapMatrix ((c ν w).map ι) = (algebraMap F AlgebraicClosureCarrier).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' AlgebraicClosureCarrier).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have y1Impl : HasDerivAtCondition s ≤ ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s :=
      Finset.single_le_sum (fun s _ => pderivInProof_11 s) (Finset.mem_range.2 (by omega))
    have y2 : HasDerivAtCondition s * (ht b + valuationLtOne_5 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s) * (W + valuationLtOne_5 F + 1) :=
      mul_le_mul y1Impl (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (finsuppAntidiagIffDegree.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have e3Impl : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := scInProof_7 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.evalEqZero_10 v)
    rw [hyf]
    simpa only [valuationStrictBound, Matrix.map_apply, hι] using this


private theorem vLeCast {V M submoduleInProof_30 χ L f d castInProof_2 η A' W V₀ expAevalIdentity matrixInProof_19 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hasCompactSupportInProof_5 : 0 ≤ castInProof_2) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWa : W ≤ a * (H + 1)) (hLamMembership : expAevalIdentity ≤ matrixInProof_19)
    (e1 : castInProof_2 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (e3Impl : ε₂ * (ε₁ + castInProof_2) * a ≤ ε / 3) (e4 : ε₂ * castInProof_2 * d ≤ ε)
    (h : V ≤ M * ((submoduleInProof_30 + χ * L) / f + castInProof_2 * η) + A' + (V₀ + ε₂ * (H + 1) + expAevalIdentity) + ε₂ * (η + castInProof_2 * (W + L + 1))) :
    V ≤ V₀ + M * ((submoduleInProof_30 + (χ + ε) * L) / f + ε * H) +
      (M * (castInProof_2 * ε₁ * (a + 1)) + A' + ε₂ + matrixInProof_19 + ε₂ * (ε₁ + castInProof_2) * (a + 1)) := by
  have hM0Impl : 0 ≤ M := by linarith
  have b1Impl : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have b2Impl : castInProof_2 * η ≤ ε / 3 * H + castInProof_2 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left b1Impl hasCompactSupportInProof_5
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have b3Impl : M * (castInProof_2 * η) ≤ M * (ε / 3 * H + castInProof_2 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left b2Impl hM0Impl
  have b4Impl : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have pointSubmoduleLePow : ε₂ * (η + castInProof_2 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + castInProof_2) * (a + 1) := by
    have c1 : castInProof_2 * (W + 1) ≤ castInProof_2 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hasCompactSupportInProof_5
    have c2 : ε₂ * (η + castInProof_2 * (W + 1)) ≤ ε₂ * ((ε₁ + castInProof_2) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have c3Impl := mul_le_mul_of_nonneg_right e3Impl hH
    have ofNatCond : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have phiInProof : ε₂ * castInProof_2 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * castInProof_2 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans e4
    have c2 : ε₂ * castInProof_2 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have phiInProof_2 : (submoduleInProof_30 + (χ + ε) * L) / f = (submoduleInProof_30 + χ * L) / f + ε * L / f := by ring
  rw [phiInProof_2]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem castCore (pl : NumberFieldPlaceCondition) (finsuppAntidiagIffDegree : MvPolynomialFinrankCondition_2) (ch : SpaceContinuousOnCondition) (core : FrameDimCondition_7) (ar : OddMvPolynomialCondition_2) :
    NumberFieldFinrankCondition_100 := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, completionEqZero⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨castInProof_2, hasCompactSupportInProof_5, polynomialPadicAlgCl_2⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := castInProof_2 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + castInProof_2) * |A₀| + castInProof_2 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => finsuppAntidiagIffDegree d s ε₁ p1
  obtain ⟨A', hc⟩ := polynomialPadicAlgCl_2 m hm
  refine ⟨m * (m - 1) / 2 * (castInProof_2 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + castInProof_2) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, hsmImpl, hV, algebraMapInProof_147⟩ := completionEqZero F K C hgen
  refine ⟨Y, s, b, V, ⟨hsmImpl.branch, ⟨hsmImpl.branch.inj, hsmImpl.ne, hsmImpl.intermediateFieldAlgebraicNumbers⟩, hsmImpl.rat.1, hsmImpl.card⟩, hsmImpl.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli hspImpl hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hspImpl, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, hspanImpl, hmo⟩ := hP s F hd b ⟨hsmImpl.branch.inj, hsmImpl.ne, hsmImpl.intermediateFieldAlgebraicNumbers⟩
  have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := hspanImpl.1; omega)
    (by positivity) hsmImpl hmo (algebraMapInProof_147 J m hm r p.1 p.2 u hspanImpl ε₂ p2) hR hspImpl hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hm2Impl : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLamMembership : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := hsmImpl.card; omega))
  have x1 : 0 ≤ ε₂ * (castInProof_2 * d) := by positivity
  have x2Impl : 0 ≤ ε₂ * ((ε₁ + castInProof_2) * |A₀|) := by positivity
  have fin := vLeCast (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hasCompactSupportInProof_5 hH hε p1 p2 rfl hsmImpl.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) hLamMembership (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end Arithmetic.Parshin.PluricanonicalDegree
