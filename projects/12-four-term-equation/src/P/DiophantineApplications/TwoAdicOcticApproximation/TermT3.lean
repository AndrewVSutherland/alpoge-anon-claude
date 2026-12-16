import P.DiophantineApplications.TwoAdicOcticApproximation.PowIdentity
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powIdentity_1114 {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ flatSndOfIsPullbackScheme, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * flatSndOfIsPullbackScheme) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := FamImpl.powIdentity_322 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := FamImpl.powIdentity_359 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem submoduleCompletion.xIdentity_174 {κ : Type} [Field κ] {G : submoduleCompletion κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨submoduleCompletion.H.comapIdentity (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((submoduleCompletion.H.comapIdentity h.1).add (submoduleCompletion.H.sumIffAeval.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨b1Impl, b2Impl⟩ := submoduleCompletion.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨b1Impl, h3 b2Impl⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t
theorem addSubgroupLam.xLeY {c f g : subringInProof_32 K t} (h : addSubgroupLam c) (h0 : c ≠ 0) (a : pairedWronskianRatio (c * f) ≤ pairedWronskianRatio (c * g)) : pairedWronskianRatio f ≤ pairedWronskianRatio g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem addSubgroupLam.xLePow_3 {c f g : subringInProof_32 K t} (h : addSubgroupLam c) (a : pairedWronskianRatio f ≤ pairedWronskianRatio g) : pairedWronskianRatio (c * f) ≤ pairedWronskianRatio (c * g) := by
  rw [h.primrecSuccNonneg_3, h.primrecSuccNonneg_3]; exact mul_le_mul_of_nonneg_left a (isOfFinOrderLeSpan _)
theorem addSubgroupLam.detNeAlgebraMap {c : subringInProof_32 K t} (h : addSubgroupLam c) (h1 : pairedWronskianRatio c = 1) (g : subringInProof_32 K t) : pairedWronskianRatio (c * g) = pairedWronskianRatio g := by rw [h.primrecSuccNonneg_3, h1, one_mul]
theorem RealDepData.mulEqInr (C : RealDepData K t) {μ a b ρ htFinrankBound c0 ofNatCond valuePos_6 connInProof_2 x1 z2Impl xz : subringInProof_32 K t} (twoInProof : addSubgroupLam μ) (valueNeZero_2 : μ ≠ 0) (hμ : pairedWronskianRatio μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : pairedWronskianRatio (a - (1 + T)) < 1) (hb : pairedWronskianRatio (b - (1 + T)) < 1)
    (h8Impl : addSubgroupLam htFinrankBound) (h0 : addSubgroupLam c0) (h4 : addSubgroupLam ofNatCond) (h5 : addSubgroupLam valuePos_6) (h6Impl : addSubgroupLam connInProof_2) (h1 : addSubgroupLam x1) (h2 : addSubgroupLam z2Impl) (h3 : addSubgroupLam xz)
    (h : pairedWronskianRatio (htFinrankBound * T ^ 8 + c0 + ofNatCond * T ^ 4 + valuePos_6 * (C.x * T ^ 5) + connInProof_2 * (C.z * T ^ 6) + x1 * (C.x * T) +
      z2Impl * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ pairedWronskianRatio (μ * ρ)) :
    pairedWronskianRatio htFinrankBound ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio c0 ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio valuePos_6 ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio z2Impl ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio xz ≤ pairedWronskianRatio ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7]
  have key := fun i => (nonnegativeBound_9 R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have b1Impl := (submoduleCompletion.xIdentity_174 (R.submoduleMembership_4 R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at b1Impl
      obtain ⟨b1Impl, phiInProof, b4Impl, phiInProof_2, b2Impl, -, b3Impl, pointSubmoduleLePow, b0Impl, -⟩ := b1Impl
      exact all b0Impl b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof (by rwa [phiInProof, zero_add] at phiInProof_2))
    ![htFinrankBound, c0, ofNatCond + xz, connInProof_2 + valuePos_6, z2Impl + x1, μ * valuePos_6, μ * x1, μ * xz]
    (all h8Impl h0 (h4.add h3) (h6Impl.add h5) (h2.add h1) (twoInProof.mul h5) (twoInProof.mul h1) (twoInProof.mul h3)) i).trans
    ((congrArg pairedWronskianRatio (by
      rw [Fin.sum_univ_eight]
      show htFinrankBound * T ^ 8 + c0 * 1 + (ofNatCond + xz) * T ^ 4 + (connInProof_2 + valuePos_6) * (C.z * T ^ 6) + (z2Impl + x1) * (C.z * T ^ 2) +
        μ * valuePos_6 * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have k4 : pairedWronskianRatio (z2Impl + x1) ≤ pairedWronskianRatio (μ * ρ) := key 4
  exact ⟨(key 0).trans (nonnegativeBound_3 _ _), (key 1).trans (nonnegativeBound_3 _ _), twoInProof.xLeY valueNeZero_2 (key 5),
    (congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (k4.trans (nonnegativeBound_3 _ _)) (twoInProof.xLeY valueNeZero_2 (key 6))), twoInProof.xLeY valueNeZero_2 (key 7)⟩
theorem matrixSubfield {c : subringInProof_32 K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : pairedWronskianRatio c = 1 :=
  (pow_eq_one_iff_of_nonneg (isOfFinOrderLeSpan c) hn).1 (by rw [← primrecSuccNonneg_2, h, nonnegativeEqOne])
theorem RealDepData.isIntegralLeNorm (C : RealDepData K t) {u c r : subringInProof_32 K t} (isUnitComap : addSubgroupLam u) (cc : addSubgroupLam c) (h1 : pairedWronskianRatio c = 1)
    (h : pairedWronskianRatio (u ^ 2 - c ^ 2) ≤ pairedWronskianRatio (2 * r)) : ∃ d, addSubgroupLam d ∧ d ^ 2 = c ^ 2 ∧ pairedWronskianRatio (u - d) ≤ pairedWronskianRatio r := by
  have key : ∀ d, addSubgroupLam d → d ^ 2 = c ^ 2 → pairedWronskianRatio (2 : subringInProof_32 K t) ≤ pairedWronskianRatio (u + d) → pairedWronskianRatio (u - d) ≤ pairedWronskianRatio r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (isUnitComap.add cd).primrecSuccNonneg_3, (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (isOfFinOrderLeSpan _)).trans h) (nonnegativePos C.valueNeZero_38)
  rcases le_or_gt (pairedWronskianRatio (2 : subringInProof_32 K t)) (pairedWronskianRatio (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.existsCharZeroIsAlgClosed, neg_sq c, key _ cc.existsCharZeroIsAlgClosed (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := nonnegativeLtR_2 b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.detNeAlgebraMap h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem RealDepData.zeta (C : RealDepData K t) {w k : subringInProof_32 K t} (h2 : w ^ 8 = 2) (matrixInProof_23 : addSubgroupLam k) (h : pairedWronskianRatio (k ^ 4 + 1) ≤ pairedWronskianRatio (w ^ 27)) :
    ∃ z, addSubgroupLam z ∧ z ^ 8 = -1 ∧ pairedWronskianRatio (k ^ 2 - z ^ 4) ≤ pairedWronskianRatio (w ^ 19) ∧ pairedWronskianRatio (k - z ^ 2) ≤ pairedWronskianRatio (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (addSubgroupLam.ackMembership.existsCharZeroIsAlgClosed : addSubgroupLam (-1 : subringInProof_32 K t)).pNeNatDegree two_pos
  obtain ⟨i', ci', e1, b1Impl⟩ := C.isIntegralLeNorm (r := w ^ 19) (matrixInProof_23.pow 2) ci (matrixSubfield four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg pairedWronskianRatio (by linear_combination -hi)).trans_le h).trans_eq (congrArg pairedWronskianRatio (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, cjImpl, rfl⟩ := ci'.pNeNatDegree two_pos
  rw [hi] at e1
  obtain ⟨j', coreCondition_6, e2, b2Impl⟩ := C.isIntegralLeNorm (r := w ^ 11) matrixInProof_23 cjImpl
    (matrixSubfield (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (b1Impl.trans_eq (congrArg pairedWronskianRatio (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, zeroLocusGt, rfl⟩ := coreCondition_6.pNeNatDegree two_pos
  exact ⟨z, zeroLocusGt, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg pairedWronskianRatio (by linear_combination -e2)).trans_le b1Impl, b2Impl⟩
theorem RealDepData.fullEqSingle (C : RealDepData K t) {μ a b w p q k l r s : subringInProof_32 K t} (twoInProof : addSubgroupLam μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : pairedWronskianRatio (a - (1 + T)) < 1) (hb : pairedWronskianRatio (b - (1 + T)) < 1) (padicIntDistinct : addSubgroupLam w) (h2 : w ^ 8 = 2) (hZDistinct_2 : pairedWronskianRatio μ = pairedWronskianRatio w) (cp : addSubgroupLam p)
    (isAdicCompleteIdeal : addSubgroupLam q) (matrixInProof_23 : addSubgroupLam k) (cl : addSubgroupLam l) (valuationIdentity_7 : pairedWronskianRatio p = 1) (instValuationSubringMax : pairedWronskianRatio q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ z1Impl z2Impl al e1 e2, addSubgroupLam z1Impl ∧ addSubgroupLam z2Impl ∧ addSubgroupLam al ∧ addSubgroupLam e1 ∧ addSubgroupLam e2 ∧ z1Impl ^ 8 = -1 ∧ z2Impl ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      pairedWronskianRatio (al * e1) < pairedWronskianRatio (2 : subringInProof_32 K t) ∧ pairedWronskianRatio (al * e2) < pairedWronskianRatio (2 : subringInProof_32 K t) ∧
      pairedWronskianRatio (C.x ^ 2 + (z1Impl * T) ^ 2 - al * (C.z * z2Impl) - e1 * (C.z * z2Impl)) < pairedWronskianRatio (2 * al) ∧
      pairedWronskianRatio (C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * T)) - e2 * (C.x * (z1Impl * T))) < pairedWronskianRatio (2 * al) := by
  have finsuppStrictBound : w ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using h2.symm)
  have hw : pairedWronskianRatio w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← primrecSuccNonneg_2, h2, C.n2Impl]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have mvPolynomialBound_4 : addSubgroupLam X := by rw [hX]; cn
  have ratFunc_6 : addSubgroupLam Y := by rw [hY]; cn
  have continuousGtFderiv : addSubgroupLam D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, flatSndOfIsPullbackScheme, e⟩ := powIdentity_1114 h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : subringInProof_32 K t} (i j n : ℕ) (y : subringInProof_32 K t), pairedWronskianRatio x ≤ pairedWronskianRatio (w ^ i) → n ≤ j + i → pairedWronskianRatio (w ^ j * x * y) ≤ pairedWronskianRatio (w ^ n) :=
    fun i j n y h hn => ((nonnegativeBound _ _).trans ((padicIntDistinct.pow j).xLePow_3 h)).trans (by
      rw [← pow_add, primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_le_pow_of_le_one (isOfFinOrderLeSpan _) hw.le hn)
  have z0 : ∀ x : subringInProof_32 K t, pairedWronskianRatio x ≤ pairedWronskianRatio (w ^ 0) := fun x => by rw [pow_zero, nonnegativeEqOne]; exact succGt x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → pairedWronskianRatio X ≤ pairedWronskianRatio (w ^ i) → pairedWronskianRatio Y ≤ pairedWronskianRatio (w ^ i) →
      pairedWronskianRatio D ≤ pairedWronskianRatio (w ^ j) → pairedWronskianRatio X ≤ pairedWronskianRatio (w ^ (n + 8)) ∧ pairedWronskianRatio Y ≤ pairedWronskianRatio (w ^ (n + 8)) ∧ pairedWronskianRatio D ≤ pairedWronskianRatio (w ^ n) ∧
        pairedWronskianRatio (k ^ 4 + 1) ≤ pairedWronskianRatio (w ^ (n + 16)) ∧ pairedWronskianRatio (l ^ 4 + 1) ≤ pairedWronskianRatio (w ^ (n + 16)) := fun i j n a1 a2 a3 mvPolynomialBound_3 toNNRealInProof_4 derivOfComplex => by
    obtain ⟨aclInProof, b0Impl, pointSubmoduleLePow, b2Impl, b3Impl⟩ := C.mulEqInr (ρ := w ^ (n + 24)) twoInProof (nonnegativeNeZero ((nonnegativePos finsuppStrictBound).trans_eq hZDistinct_2.symm)) (hZDistinct_2.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg pairedWronskianRatio e).trans_le (by
        rw [nonnegativeIdentity, twoInProof.primrecSuccNonneg_3, hZDistinct_2, ← padicIntDistinct.primrecSuccNonneg_3, ← pow_succ']
        exact (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 (addGt_3 (addGt_3 (mono i 26 _ W₁ toNNRealInProof_4 a1) (mono i 26 _ W₂ mvPolynomialBound_3 a1))
          (mono j 34 _ W₃ derivOfComplex a2)) (mono 0 36 _ 1 (z0 flatSndOfIsPullbackScheme) a3))))
    rw [nonnegativeIdentity, mul_assoc, cp.detNeAlgebraMap valuationIdentity_7, isAdicCompleteIdeal.detNeAlgebraMap instValuationSubringMax, add_comm n, pow_add] at b3Impl
    replace b3Impl := (padicIntDistinct.pow 24).xLeY (pow_ne_zero _ finsuppStrictBound) b3Impl
    rw [nonnegativeIdentity, isAdicCompleteIdeal.detNeAlgebraMap instValuationSubringMax, show n + 24 = 14 + (n + 10) by ring, pow_add] at pointSubmoduleLePow
    rw [cp.detNeAlgebraMap valuationIdentity_7, show n + 24 = 14 + (n + 10) by ring, pow_add] at b2Impl
    have c1 : pairedWronskianRatio Y ≤ pairedWronskianRatio (w ^ (n + 8)) := (((cp.pow 2).detNeAlgebraMap (by rw [primrecSuccNonneg_2, valuationIdentity_7, one_pow]) Y).symm.trans
      (congrArg pairedWronskianRatio (by ring))).trans_le (addGt_3 (mono _ 0 _ 1 ((padicIntDistinct.pow 14).xLeY (pow_ne_zero _ finsuppStrictBound) pointSubmoduleLePow) (by omega))
        (mono n 8 _ k b3Impl (by omega)))
    have c3Impl : pairedWronskianRatio X ≤ pairedWronskianRatio (w ^ (n + 8)) := (((isAdicCompleteIdeal.pow 2).detNeAlgebraMap (by rw [primrecSuccNonneg_2, instValuationSubringMax, one_pow]) X).symm.trans
      (congrArg pairedWronskianRatio (by ring))).trans_le (nonnegativeLeR (mono _ 0 _ 1 ((padicIntDistinct.pow 14).xLeY (pow_ne_zero _ finsuppStrictBound) b2Impl) (by omega))
        (mono n 8 _ l b3Impl (by omega)))
    rw [nonnegativeIdentity] at aclInProof
    exact ⟨c3Impl, c1, b3Impl,
      (congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (mono _ 0 _ 1 aclInProof (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (mono _ 0 _ 1 b0Impl (by omega)) (mono _ 8 _ (l ^ 2) c3Impl (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, a4Impl, ackBound_2⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨z1Impl, c1, e1, -, b1Impl⟩ := C.zeta h2 matrixInProof_23 a4Impl
  obtain ⟨z2Impl, c3Impl, e2, b2Impl, b3Impl⟩ := C.zeta h2 cl ackBound_2
  obtain ⟨ε, hAddEqAddMul, e3Impl, b4Impl⟩ := C.isIntegralLeNorm (u := (p * z2Impl ^ 7) ^ 2) (r := w ^ 11) (by cn) addSubgroupLam.ackMembership nonnegativeEqOne
    (((congrArg pairedWronskianRatio (by linear_combination (z2Impl ^ 8 - 1) * (z2Impl ^ 16 + 1) * e2 - z2Impl ^ 28 * hX)).trans_le
      ((nonnegativeBound_3 (z2Impl ^ 28) _).trans (addGt_3 a1 b2Impl))).trans_eq (congrArg pairedWronskianRatio (by linear_combination w ^ 11 * h2)))
  have pointSubmoduleLePow : pairedWronskianRatio ((q * z1Impl ^ 7) ^ 2 - ε) ≤ pairedWronskianRatio (w ^ 11) := (congrArg pairedWronskianRatio (by
      linear_combination p ^ 2 * z2Impl ^ 14 * (z1Impl ^ 8 - 1) * e1 - q ^ 2 * z1Impl ^ 14 * (z2Impl ^ 8 - 1) * e2 +
        (z1Impl * z2Impl) ^ 14 * hD)).trans_le (nonnegativeLeR b4Impl ((nonnegativeBound_3 ((z1Impl * z2Impl) ^ 14) _).trans
      (addGt_3 (nonnegativeLeR a3 ((nonnegativeBound _ (p ^ 2)).trans b1Impl)) ((nonnegativeBound _ (q ^ 2)).trans b3Impl))))
  obtain ⟨η, commuteInProof_15, rfl⟩ := hAddEqAddMul.pNeNatDegree two_pos
  have hNonnegativeEqMatrixSubfield : pairedWronskianRatio η = 1 := matrixSubfield four_ne_zero (by linear_combination e3Impl)
  have lt : ∀ i j, i < j → pairedWronskianRatio (w ^ j) < pairedWronskianRatio (w ^ i) := fun i j h => by
    rw [primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_lt_pow_right_of_lt_one₀ (nonnegativePos finsuppStrictBound) hw h
  have fin : ∀ {P : subringInProof_32 K t}, pairedWronskianRatio (P ^ 2 - η ^ 2) ≤ pairedWronskianRatio (w ^ 11) → pairedWronskianRatio (w ^ 2 * η * (w ^ 2 * (-P - η))) < pairedWronskianRatio (2 : subringInProof_32 K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : pairedWronskianRatio (-P - η) < 1 := (nonnegativeEqDet (g := w ^ 0) ((congrArg pairedWronskianRatio e).trans_lt ((nonnegativeLtR_2 (h.trans_lt (lt 0 11 (by omega)))
      ((nonnegativeBound _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg pairedWronskianRatio (by ring))))).trans_le (succGt _)
    have f2 : pairedWronskianRatio (-P - η) < pairedWronskianRatio (w ^ 4) := nonnegativeEqDet ((congrArg pairedWronskianRatio e).trans_lt ((nonnegativeLtR_2 (h.trans_lt (lt 8 11 (by omega)))
      ((padicIntDistinct.pow 8).valuationStrictBound_2 (pow_ne_zero _ finsuppStrictBound) ((nonnegativeBound_3 _ _).trans_lt f1))).trans_eq (congrArg pairedWronskianRatio (by ring))))
    exact ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeBound_3 η _)).trans_lt (((padicIntDistinct.pow 4).up (pow_ne_zero _ finsuppStrictBound) f2).trans_eq
      (congrArg pairedWronskianRatio (by linear_combination h2)))
  have hMulIdentityEqAckMonoRight : pairedWronskianRatio (w ^ 10) = pairedWronskianRatio (2 * (w ^ 2 * η)) := (commuteInProof_15.detNeAlgebraMap hNonnegativeEqMatrixSubfield _).symm.trans
    (congrArg pairedWronskianRatio (by linear_combination w ^ 2 * η * h2))
  refine ⟨z1Impl, z2Impl, w ^ 2 * η, w ^ 2 * (-(p * z2Impl ^ 7) - η), w ^ 2 * (-(q * z1Impl ^ 7) - η), c1, c3Impl,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * e3Impl + h2,
    fin b4Impl, fin pointSubmoduleLePow, ?_, ?_⟩
  · exact ((congrArg pairedWronskianRatio (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (nonnegativeLtR_2
      ((nonnegativeBound _ r).trans_lt (lt 10 14 (by omega))) (((nonnegativeBound _ (T ^ 2)).trans b1Impl).trans_lt (lt 10 11 (by omega))))).trans_eq hMulIdentityEqAckMonoRight
  · exact ((congrArg pairedWronskianRatio (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (nonnegativeLtR_2
      ((nonnegativeBound _ s).trans_lt (lt 10 14 (by omega))) (b3Impl.trans_lt (lt 10 11 (by omega))))).trans_eq hMulIdentityEqAckMonoRight

end Arithmetic.TwoAdicEighthPowers
