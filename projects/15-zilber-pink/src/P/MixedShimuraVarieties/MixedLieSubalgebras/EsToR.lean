import P.MixedShimuraVarieties.MixedLieSubalgebras.ToRMulVecSmul

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties

variable {g r M : ℕ}

structure RealDepData : Prop where
  l2Impl : TendstoFilterCondition
  a2 : submoduleMatrix_4
  valuationSubringMembership : SubmoduleCondition_9
  m1 : SubringSubalgebraCondition
  prodEqMul : CharZeroSymplecticGroupCondition
  maxLeMaxRightMap : MorGtIsSymmCondition
  modelInProof : DetMatrixCondition
  hf : IdealMvPolynomialCondition_3
  b1Impl : B1Impl
  law : ProbabilityMeasureMeasureCondition

theorem oneNeZeroOneSmul {κ : Type} (x : κ → ℂ) : IdealIndRenameBindData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem invNeZeroSmulSmul {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem mulNeZeroSmulSmul {κ : Type} {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem powEqI (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def finsuppAntidiagIffDegree (o : Ox r) : Fin r → ℝ := cardIdentity_2 (evalIff_4 o)
def fderivGt (S : Pt r) (o : Ox r) : ℂ := fderivEqZero (finsuppAntidiagIffDegree o) ⬝ᵥ S *ᵥ fderivEqZero (finsuppAntidiagIffDegree o)
def ringHomEqSupport (j : Fin r) : Ox r := some ⟨(j, j), le_rfl⟩

theorem morGtIdentity {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (o : Ox r) (c : toLexInProof g M) :
    co M T (o, c) = ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ finsuppAntidiagIffDegree o) c * ex (fderivGt (ssImpl T) o / 2) := by
  rw [addIdentity_11 hT, inlIdentityEqCardIdentity]; rfl

theorem singleIdentity_96 (j : Fin r) : finsuppAntidiagIffDegree (ringHomEqSupport j) = Pi.single j 1 := by
  funext k; simp [finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, ringHomEqSupport, Pi.single_apply]

theorem singleIdentity_71 (j : Fin r) : fderivEqZero (finsuppAntidiagIffDegree (ringHomEqSupport j)) = Pi.single j 1 := by
  funext k; simp [fderivEqZero, singleIdentity_96, Pi.single_apply, apply_ite]

theorem fderivGtIdentity (S S' : Pt r) (o : Ox r) : fderivGt (S + S') o = fderivGt S o + fderivGt S' o := by
  rw [fderivGt, add_mulVec, dotProduct_add]; rfl

theorem fderivGtIdentity_3 (A : subalgebraInProof_3 r ℝ) (o : Ox r) : fderivGt (matrixInProof_12 A) o = ((finsuppAntidiagIffDegree o ⬝ᵥ A *ᵥ finsuppAntidiagIffDegree o : ℝ) : ℂ) := by
  rw [sumIdentity_90, matrixIdentity_510]; rfl

theorem existsIsRelPrimePderiv {D : Pt r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = fderivGt D (ringHomEqSupport i) ∨ ∃ o, 2 * D i j = fderivGt D o - fderivGt D (ringHomEqSupport i) - fderivGt D (ringHomEqSupport j) := by
  have h0 : ∀ i, fderivGt D (ringHomEqSupport i) = D i i := fun i => by simp [fderivGt, singleIdentity_71]
  have h1 : ∀ i j (h : i < j), fderivGt D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : fderivEqZero (finsuppAntidiagIffDegree (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, a, h.ne]
      · by_cases b : k = j
        · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, b, h.ne']
        · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, a, b]
    simp [fderivGt, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem mulMembershipIdentity (γ : matrixSymplecticGroup g ℚ) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) (i : idealMvPowerSeries_2 g) (j : Fin r) :
    mulMembership γ b c (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j))) = b i j := by simp [mulMembership, detEqFromCols]

theorem mulMembershipEqMul (γ : matrixSymplecticGroup g ℚ) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) (i j : Fin r) :
    mulMembership γ b c (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [mulMembership, detEqFromCols]

namespace RealDepData
variable (X : RealDepData) {γ δ : submoduleAddSubmonoid (g + r)} {γ₀ : submoduleAddSubmonoid g} {b : subringInProof_9 g r ℤ} {c : subalgebraInProof_3 r ℚ} {T : Pt (g + r)}
include X

theorem baseVarInProof_6 : baseVarInProof (1 : submoduleAddSubmonoid (g + r)) := let ⟨P, h⟩ := (X.prodEqMul g r).2.1; (h _).1 P.one_mem
theorem baseVarInProof_5 (h1 : baseVarInProof γ) (h2 : baseVarInProof δ) : baseVarInProof (γ * δ) :=
  let ⟨P, h⟩ := (X.prodEqMul g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem baseVarInProof_3 (h1 : baseVarInProof γ) : baseVarInProof γ⁻¹ := let ⟨P, h⟩ := (X.prodEqMul g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem arithmeticActionMembership (h : baseVarInProof γ) (hT : T ∈ detEqUniv g r) : arithmeticActionImpl γ.1 T ∈ detEqUniv g r := by
  rw [(X.l2Impl _).1]; exact ((X.modelInProof g r T hT).2.2.2 _ ((X.prodEqMul g r).2.2.1 γ h).1).1

theorem arithmeticActionIdentity (h : baseVarInProof γ) (h' : baseVarInProof δ) (hT : T ∈ detEqUniv g r) : arithmeticActionImpl (γ * δ).1 T = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 T) := by
  have e : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.l2Impl _).1, (X.l2Impl _).1, (X.l2Impl _).1, e]
  exact ((X.modelInProof g r T hT).2.2.2 _ ((X.prodEqMul g r).2.2.1 δ h').1).2.2 _ ((X.prodEqMul g r).2.2.1 γ h).1

theorem arithmeticActionEqEval (T : Pt (g + r)) : arithmeticActionImpl (1 : submoduleAddSubmonoid (g + r)).1 T = T := by
  have e : derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.l2Impl _).1, e]; exact ((X.l2Impl _).2.2.1 T).1

theorem arithmeticActionMembership_12 (γ₀ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl γ₀.1 τ ∈ pNeEval g := by
  rw [(X.l2Impl _).1]; exact (((X.l2Impl g).2.2.2 _ ((X.l2Impl g).2.1 γ₀).1).2 τ hτ).1

theorem isSymmInProof_10 (h : baseVarInProof γ) (e : derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.prodEqMul g r).1 ℚ).1 _).1 ((X.prodEqMul g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (mulMembershipIdentity (derivationInProof γ₀.1) _ c i j).symm.trans (by rw [e', mulMembershipIdentity])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((mulMembershipEqMul (derivationInProof γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', mulMembershipEqMul]))
  exact hc

theorem arithmeticActionIdentity_9 (h : baseVarInProof γ) (e : derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (b.map Int.cast) c) (hT : T ∈ detEqUniv g r) :
    arithmeticActionImpl γ.1 T = mvPolynomialEqAeval (arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) (toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 (b.map Int.cast))
      (ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T))) := by
  obtain ⟨a1, a2, -⟩ := (X.maxLeMaxRightMap g r).1 T hT
  have := ((X.maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ a2).2.2.2.2 _ ((X.l2Impl g).2.1 γ₀).1 (b.map Int.cast) c (X.isSymmInProof_10 h e)
  rwa [a1, ← e, ← (X.l2Impl _).1, ← (X.l2Impl _).1] at this

theorem arithmeticActionIdentity_69 (h : baseVarInProof γ) (e : derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (b.map Int.cast) c) (hT : T ∈ detEqUniv g r) :
    rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) ∧ morGt (arithmeticActionImpl γ.1 T) = toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 (b.map Int.cast) ∧
      ssImpl (arithmeticActionImpl γ.1 T) = ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T)) := by
  obtain ⟨-, b2Impl, b3Impl, b4Impl, -⟩ := (X.maxLeMaxRightMap g r).2.1 _ (X.arithmeticActionMembership_12 γ₀ (τ := rankLeMinpoly T) hT.2)
    (toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 (b.map Int.cast))
    (ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (b.map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T)))
    (((X.maxLeMaxRightMap g r).1 T hT).2.1.add (IsSymm.map (((X.isSymmInProof_10 h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.arithmeticActionIdentity_9 h e hT]
  exact ⟨b2Impl, b3Impl, b4Impl⟩

theorem arithmeticActionEqEvalIff (h : baseVarInProof γ) (e : derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (b.map Int.cast) c) (hT : T ∈ detEqUniv g r) (o : Ox r)
    (k : toLexInProof g M) : co M (arithmeticActionImpl γ.1 T) (o, k) =
      ex (mulEqSubmonoid (b *ᵥ evalIff_4 o) / 2 + (aevalMembership (b *ᵥ evalIff_4 o) (ixImpl k) : ℂ) / M + fderivGt (matrixInProof_12 (matrixInProof_4 c)) o / 2) *
        ringHomBound M (arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) (toR (derivationInProof γ₀.1) *ᵥ morGt T *ᵥ finsuppAntidiagIffDegree o) k * ex (fderivGt (ssImpl T) o / 2) := by
  obtain ⟨p1, p2, p3Impl⟩ := X.arithmeticActionIdentity_69 h e hT
  have e1 : matrixInProof_4 (b.map Int.cast) *ᵥ finsuppAntidiagIffDegree o = cardIdentity_2 (b *ᵥ evalIff_4 o) := (cardIdentityEqMatrix _ _).symm
  rw [morGtIdentity (X.arithmeticActionMembership h hT), p1, p2, p3Impl, add_mulVec, e1, ← mulVec_mulVec, cardIdentityEqSubringIdentity, fderivGtIdentity, fderivGtIdentity_3, fderivGtIdentity_3, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, mulIdentity_616, e1, ← mulVec_mulVec, ← subringIdentity, mul_right_comm, ← addEqMul,
    mul_right_comm, ← addEqMul, smul_eq_mul]
  congr 2
  push_cast; ring

theorem arithmeticActionDistinct_3 (hM : 0 < M) (h2 : 2 ∣ M) (h : baseVarInProof γ) : ∃ (π : toLexInProof g M ≃ toLexInProof g M) (n : elimAddCases g r M → ℤ),
    ∀ T ∈ detEqUniv g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (arithmeticActionImpl γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.prodEqMul g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := arithmeticActionDistinct_2 X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * mulEqSubmonoid (b *ᵥ evalIff_4 k.1) + 4 * aevalMembership (b *ᵥ evalIff_4 k.1) (ixImpl (π k.2)) +
    M * (evalIff_4 k.1 ⬝ᵥ c *ᵥ evalIff_4 k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (rankLeMinpoly T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : fderivGt (matrixInProof_12 (matrixInProof_4 ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((evalIff_4 o ⬝ᵥ c *ᵥ evalIff_4 o : ℤ) : ℂ) := by
    simp only [fderivGt, fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, matrixInProof_12, matrixInProof_4, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have k1Impl : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, addEqMul]; ring
  rw [X.arithmeticActionEqEvalIff h e hT, H, morGtIdentity hT, e1]
  refine k1Impl _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem coeffMembershipIdentity_2 (hM : 0 < M) (h2 : 2 ∣ M) (h : baseVarInProof γ) {T' : Pt (g + r)} (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r)
    (hp : IdealIndRenameBindData (co M T) (co M T')) : IdealIndRenameBindData (co M (arithmeticActionImpl γ.1 T)) (co M (arithmeticActionImpl γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.arithmeticActionDistinct_3 hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, algebraMapIdentity_6⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), algebraMapIdentity_6, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subgroupIffBaseVar (γ : submoduleAddSubmonoid (g + r)) :
    γ ∈ subgroupInProof_5 g r M ↔ baseVarInProof γ ∧ ∀ T ∈ detEqUniv g r, IdealIndRenameBindData (co M T) (co M (arithmeticActionImpl γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.baseVarInProof_6, fun T _ => by rw [X.arithmeticActionEqEval]; exact oneNeZeroOneSmul _⟩
  | mul γ δ _ _ h h' => exact ⟨X.baseVarInProof_5 h.1 h'.1, fun T hT => by
      rw [X.arithmeticActionIdentity h.1 h'.1 hT]; exact mulNeZeroSmulSmul (h'.2 T hT) (h.2 _ (X.arithmeticActionMembership h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.baseVarInProof_3 h.1, fun T hT => invNeZeroSmulSmul ?_⟩
    have := h.2 _ (X.arithmeticActionMembership (X.baseVarInProof_3 h.1) hT)
    rwa [← X.arithmeticActionIdentity h.1 (X.baseVarInProof_3 h.1) hT, mul_inv_cancel, X.arithmeticActionEqEval] at this

theorem baseVarMembership (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (submoduleAddSubmonoid (g + r)), ∀ γ, baseVarInProof γ →
    (∀ δ ∈ subgroupInProof_5 g r M, γ * δ * γ⁻¹ ∈ subgroupInProof_5 g r M) ∧ ∃ γ' ∈ G, baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ subgroupInProof_5 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : submoduleAddSubmonoid (g + r) // baseVarInProof γ} := ⟨⟨1, X.baseVarInProof_6⟩⟩
  choose π n H using fun γ : {γ : submoduleAddSubmonoid (g + r) // baseVarInProof γ} => X.arithmeticActionDistinct_3 (M := M) hM h2 γ.2
  let d : {γ : submoduleAddSubmonoid (g + r) // baseVarInProof γ} → (toLexInProof g M ≃ toLexInProof g M) × (elimAddCases g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.subgroupIffBaseVar δ).1 hδ
    have hi := X.baseVarInProof_3 h
    refine (X.subgroupIffBaseVar _).2 ⟨X.baseVarInProof_5 (X.baseVarInProof_5 h h1) hi, fun T hT => ?_⟩
    have hT' := X.arithmeticActionMembership hi hT
    have := X.coeffMembershipIdentity_2 hM h2 h hT' (X.arithmeticActionMembership h1 hT') (h3 _ hT')
    rwa [← X.arithmeticActionIdentity h hi hT, mul_inv_cancel, X.arithmeticActionEqEval, ← X.arithmeticActionIdentity h h1 hT',
      ← X.arithmeticActionIdentity (X.baseVarInProof_5 h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.baseVarInProof_3 γ'.2
    refine ⟨γ'.2, (X.subgroupIffBaseVar _).2 ⟨X.baseVarInProof_5 hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, mvPolynomialSubring⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.coeffMembershipIdentity_2 hM h2 hi (X.arithmeticActionMembership γ'.2 hT) (X.arithmeticActionMembership h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← mulEqPow q, ← addEqMul]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, mvPolynomialSubring (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.arithmeticActionIdentity hi γ'.2 hT, inv_mul_cancel, X.arithmeticActionEqEval, ← X.arithmeticActionIdentity hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hG : ValuationCondition g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ →
    ∃ (π : Ox r → toLexInProof g M ≃ toLexInProof g M) (ζ : elimAddCases g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ detEqUniv g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (arithmeticActionImpl γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.maxIdentity.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [powEqI, ← mulEqPow (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (toLexInProof g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.arithmeticActionDistinct_3 hM (dvd_trans ⟨2, rfl⟩ hG.maxIdentity.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, mvPolynomialSubring⟩ := H T hT
  refine ⟨s, ?_, mvPolynomialSubring⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.prodEqMul g r).2.2.1 γ h
  obtain ⟨π', ζ', z1Impl, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (rankLeMinpoly T) hT.2
  let ρ : Equiv.Perm (toLexInProof g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * spanBound M (rankLeMinpoly T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * spanBound M (rankLeMinpoly T) i ^ (8 * M ^ 2) := fun i => by
    have := mvPolynomialSubring (none, i)
    rw [spanBoundIdentity (X.arithmeticActionMembership h hT).1, spanBoundIdentity hT.1, (X.arithmeticActionIdentity_69 h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, z1Impl, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * spanBound M (rankLeMinpoly T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * spanBound M (rankLeMinpoly T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.maxIdentity).2.2.2.1 (rankLeMinpoly T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (toLexInProof g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.maxLeMaxRightMap g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end RealDepData

end OptimalSubvarieties.B
