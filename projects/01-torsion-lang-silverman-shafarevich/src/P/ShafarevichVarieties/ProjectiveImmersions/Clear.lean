import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace ProjectiveVarieties.Hodge
namespace hMap_24
variable {n N : ℕ} {y v : E n}

theorem tendstoGtAtTop_4 {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => matrixInProof (f z) (g z)) (matrixInProof f' (g y) + matrixInProof (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem hasLineDerivAtGtAdd_2 {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem hasLineDerivAtFderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem hasLineDerivAtGtAdd {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem matrixEqStar_7 (c : ℂ) (a b : E N) : matrixInProof (c • a) b = star c * matrixInProof a b := by rw [matrixInProof, matrixInProof, star_smul, smul_dotProduct, smul_eq_mul]
theorem matrixIdentity_950 (c : ℂ) (a b : E N) : matrixInProof a (c • b) = c * matrixInProof a b := by rw [matrixInProof, matrixInProof, dotProduct_smul, smul_eq_mul]
theorem matrixIdentity_173 (a b b' : E N) : matrixInProof a (b + b') = matrixInProof a b + matrixInProof a b' := dotProduct_add _ _ _
theorem matrixIdentity_156 (a b b' : E N) : matrixInProof a (b - b') = matrixInProof a b - matrixInProof a b' := dotProduct_sub _ _ _
theorem matrixNeInl {p : E n → E N} (h : AnalyticAtFderivCondition_2 p y) : matrixInProof (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : matrixInProof x x ≠ 0) : matrixInProof_140 x a b = (matrixInProof b a * matrixInProof x x - matrixInProof x a * matrixInProof b x) / matrixInProof x x ^ 2 := by
  rw [matrixInProof_140]; field_simp
end hMap_24
open hMap_24

theorem matrixFderivMap : PosDefMatrixCondition → AnalyticAtMatrixCondition_2 := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, smImpl, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, AnalyticAtFderivCondition_2 p z → ∀ a, matrixInProof (fderiv ℂ p z a) (Y z - fderiv ℂ p z (evalEqZero_12 p Y z)) * matrixInProof (p z) (p z) -
      matrixInProof (p z) (Y z - fderiv ℂ p z (evalEqZero_12 p Y z)) * matrixInProof (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (matrixNeInl hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (matrixNeInl hz))
  have hw := ((smImpl (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (hasLineDerivAtFderiv hY v) (hasLineDerivAtGtAdd (hasLineDerivAtFderiv hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (hasLineDerivAtGtAdd_2 (tendstoGtAtTop_4 (g := fun z => Y z - fderiv ℂ p z (evalEqZero_12 p Y z)) (hasLineDerivAtFderiv hq v) (hV v)) (tendstoGtAtTop_4 (hasLineDerivAtFderiv hp.1 v) (hasLineDerivAtFderiv hp.1 v)))
      (hasLineDerivAtGtAdd_2 (tendstoGtAtTop_4 (g := fun z => Y z - fderiv ℂ p z (evalEqZero_12 p Y z)) (hasLineDerivAtFderiv hp.1 v) (hV v)) (tendstoGtAtTop_4 (hasLineDerivAtFderiv hq v) (hasLineDerivAtFderiv hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have k1Impl := key u
  have k2Impl := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have analyticAtGtPolynomial : normLeSingle (fderiv ℝ (evalEqZero_12 p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (evalEqZero_12 p Y) y u + I • fderiv ℝ (evalEqZero_12 p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (matrixNeInl hp), clear (matrixNeInl hp), analyticAtGtPolynomial]
  congr 1
  generalize Y y - fderiv ℂ p y (evalEqZero_12 p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, matrixEqStar_7, matrixIdentity_950, matrixIdentity_173, matrixIdentity_156,
    star_def, conj_I] at k1Impl k2Impl ⊢
  refine mul_left_cancel₀ (matrixNeInl hp) ?_
  have i2Impl := I_mul_I
  grind

end ProjectiveVarieties.Hodge
