module
public import P.SerreUniformityBounds.WeilRepresentationForms.ElimInrDep

@[expose] public section

namespace Corollaries

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace CorollariesCondition_23

open valuationInProof

namespace BilinMapToQuadraticMapTheory

variable {p : ℕ} [Fact p.Prime]


private theorem matrixTraceFinTwoNe {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨htrImpl, hdetImpl⟩ := hJImpl
  rw [Matrix.trace_fin_two] at htrImpl
  constructor
  · intro h
    apply hdetImpl (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * htrImpl
  · intro h
    apply hdetImpl (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * htrImpl

private theorem zModEqAdd_17 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    zMod_76 J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [zMod_76, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem vEqZero_47 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) {v : Fin 2 → ZMod p}
    (h : zMod_76 J v = 0) : v = 0 := by
  have h10Impl := (matrixTraceFinTwoNe hJImpl).1
  obtain ⟨htrImpl, hdetImpl⟩ := hJImpl
  rw [Matrix.trace_fin_two] at htrImpl
  rw [zModEqAdd_17] at h
  by_cases hv1 : v 1 = 0
  · have hv0Impl : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [h10Impl] using this
    ext i; fin_cases i <;> simp [hv0Impl, hv1]
  · exfalso
    apply hdetImpl ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * htrImpl

private theorem zModIdentity_281 {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (hdetImpl : g.det = 1) (v : Fin 2 → ZMod p) :
    zMod_76 J (g *ᵥ v) = ε * zMod_76 J v := by
  have hMulIdentity_10 : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, hMulIdentity_10, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [zMod_76, key]
  rw [Matrix.det_fin_two] at hdetImpl
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * hdetImpl

private theorem wEqZero_10 {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) (hhv : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hhv,
      Matrix.mulVec_zero, smul_zero]
  have hn : zMod_76 J v ≠ 0 := fun h0 => hvImpl (vEqZero_47 hJImpl h0)
  rw [zModEqAdd_17] at hn
  have e1 := congrFun hhv 0
  have e2 := congrFun hhv 1
  have e3Impl := congrFun hu 0
  have e4 := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 e3Impl e4
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have h00Impl : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * e3Impl)).resolve_right hn
  have h01Impl : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * e3Impl - u0 * e1)).resolve_right hn
  have h10Impl : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * e4)).resolve_right hn
  have h11Impl : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * e4 - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00Impl, h01Impl, h10Impl, h11Impl]

theorem zModIdentity_310 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J)
    (v : Fin 2 → ZMod p) : zMod_76 J (g.1 *ᵥ v) = zMod_76 J v ∨ zMod_76 J (g.1 *ᵥ v) = -zMod_76 J v := by
  have hdetImpl : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using zModIdentity_281 (ε := 1) (by norm_num) (by rw [one_smul]; exact h) hdetImpl v
  · right
    simpa using zModIdentity_281 (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) hdetImpl v

theorem powIdentity_328 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) {g : SL(2, ZMod p)}
    (hg : g ∈ zMod_21 J) (h10Impl : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have hValueNeZero_34 := (matrixTraceFinTwoNe hJImpl).1
  have hdetImpl : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, h10Impl] at hdetImpl
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have mulIdentity_22 := congrFun (congrFun h 0) 0
    have subNeZero := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10Impl] at mulIdentity_22 subNeZero
    have h11Impl : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination subNeZero
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hValueNeZero_34)
    have h01Impl : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination mulIdentity_22
      exact (mul_eq_zero.mp this).resolve_right hValueNeZero_34
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [h11Impl] at hdetImpl; linear_combination hdetImpl
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10Impl, h01Impl, h11Impl] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10Impl, h01Impl, h11Impl] <;> linear_combination h0
  · have subNeZero := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10Impl, Matrix.neg_apply] at subNeZero
    have h11Impl : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination subNeZero
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hValueNeZero_34)
    rw [h11Impl] at hdetImpl
    linear_combination -hdetImpl

private theorem mulEqZMod_3 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ zMod_21 J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem aEqB_31 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := wEqZero_10 hJImpl h0 hvImpl (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem zModBound_35 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J)
    {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((zMod_21 J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (zMod_21 J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact aEqB_31 hJImpl ha.2 hb.2 hvImpl (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases mulEqZMod_3 (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem univBound_10 {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have hdegImpl : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hNeInProof : P ≠ 0 := by intro h; rw [h] at hdegImpl; simp at hdegImpl
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hNeInProof]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := hdegImpl ▸ Polynomial.card_roots' P

private theorem univLeMul_4 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have hValueNeZero_34 := (matrixTraceFinTwoNe hJImpl).1
  have he : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hcol : ∀ g : SL(2, ZMod p), g.1 *ᵥ ![1, 0] = ![g 0 0, g 1 0] := by
    intro g; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fiber : ∀ c : ZMod p, (S.filter fun g => g 1 0 = c).card ≤ 2 := by
    intro c
    calc _ ≤ ((S.filter fun g => g 1 0 = c).image fun g => g 0 0).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          refine aEqB_31 hJImpl ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * zMod_76 J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := zModIdentity_281 hε hg.1 g.2 ![1, 0]
          rw [hcol, zModEqAdd_17, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := univBound_10 hValueNeZero_34
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem zModLePow_8 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) :
    (zMod_21 J).card ≤ 4 * p := by
  classical
  calc (zMod_21 J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases mulEqZMod_3 hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (univLeMul_4 hJImpl (by norm_num)) (univLeMul_4 hJImpl (by norm_num)))
    _ = 4 * p := by ring

noncomputable def quadraticFormZMod (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem zModIdentity_190 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    quadraticFormZMod J ![a, b] = zMod_76 J ![2⁻¹ * b, 48 * a] := by
  simp [quadraticFormZMod, zMod_76, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem zModLeLog (hE : PrimeQuadraticFormCondition) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ zMod_21 J, ((elimInrDep_7 p A B).filter fun v => g.1 *ᵥ v ∈ elimInrDep_7 p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have zMod_269 : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with hZImpl
  set evalIff_4 : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with hValuationEqOne_3
  set N := zMod_21 J with hN
  set Q := quadraticFormZMod J with hQEqAdd
  have prodMulDistribHprod : elimInrDep_7 p A B = Z.image evalIff_4 := rfl
  have hz0Impl : ∀ z ∈ Z, evalIff_4 z = 0 → z = 0 := by
    intro z hz h
    simp only [hZImpl, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [hValuationEqOne_3, zMod_269, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have comapAlgebraMap_11 : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = zMod_76 J (evalIff_4 z) := fun z =>
    zModIdentity_190 J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', hQEqAdd, zModIdentity_190] at hx
    have h0 := vEqZero_47 hJImpl hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [zMod_269, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have step1Impl : ∀ g : SL(2, ZMod p), ((elimInrDep_7 p A B).filter fun v => g.1 *ᵥ v ∈ elimInrDep_7 p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ evalIff_4 z = evalIff_4 z' then 1 else 0 := by
    intro g
    rw [prodMulDistribHprod, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ evalIff_4 z = evalIff_4 z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with hBallIdentity_2
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ evalIff_4 z = evalIff_4 z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have hv0Impl : evalIff_4 z = 0 := by subst h0; ext i; fin_cases i <;> simp [hValuationEqOne_3]
      by_cases h0Impl : z' = 0
      · subst h0 h0Impl
        have : (N.filter fun g =>         g.1 *ᵥ evalIff_4 0 = evalIff_4 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : evalIff_4 z' ≠ 0 := fun  h => h0Impl (hz0Impl z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ evalIff_4 z = evalIff_4 z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [hv0Impl, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have hvImpl : evalIff_4 z ≠ 0 := fun h => h0 (hz0Impl z hz h)
      by_cases hNeInProof : (N.filter fun g => g.1 *ᵥ evalIff_4 z = evalIff_4 z').Nonempty
      · obtain ⟨g, hg⟩ := hNeInProof
        rw [Finset.mem_filter] at hg
        have key := zModIdentity_310 hg.1 (evalIff_4 z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ evalIff_4 z = evalIff_4 z').card ≤ 2 := zModBound_35 hJImpl hvImpl (evalIff_4 z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [comapAlgebraMap_11, comapAlgebraMap_11, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [comapAlgebraMap_11, comapAlgebraMap_11, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hNeInProof, Finset.card_empty]
        exact Nat.zero_le _
  have hzeroImpl : (0 : ℤ × ℤ) ∈ Z := by simp [hZImpl]
  have hsum : (∑ g ∈ N, ((elimInrDep_7 p A B).filter fun v => g.1 *ᵥ v ∈ elimInrDep_7 p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((elimInrDep_7 p A B).filter fun v => g.1 *ᵥ v ∈ elimInrDep_7 p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ evalIff_4 z = evalIff_4 z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => step1Impl g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ evalIff_4 z = evalIff_4 z').card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = 0 ∧ z' = 0 then N.card else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => step3 z hz z' hz'
      _ = N.card + 2 * E 1 + 2 * E (-1) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hBallIdentity_2, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', hzeroImpl]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have hNBound_5 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast zModLePow_8 hJImpl
  have hcast : ((∑ g ∈ N, ((elimInrDep_7 p A B).filter fun v => g.1 *ᵥ v ∈ elimInrDep_7 p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [hBallIdentity_2] at hcast
  linarith


private theorem normBoundInProof_240 (φ : ZMod p → ℂ) (a b : ZMod p) : ‖starRingEndInProof_2 φ a b‖ ≤ arithmeticInProof_14 φ := by
  unfold starRingEndInProof_2 arithmeticInProof_14
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * zModStdAddChar_4 (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * zModStdAddChar_4 (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, zModStdAddChar_4, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem vMembership_28 {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ elimInrDep_7 p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold elimInrDep_7
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def bilinMap (m : ℕ) : ℕ := 2 ^ m

private theorem leTransPowLePowRightLe_6 (m : ℕ) (h : 3 ≤ m) : 5 ≤ bilinMap m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem pBound_12 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : 5 ≤ p :=
  (leTransPowLePowRightLe_6 (2 ^ 160) (by norm_num)).trans hp

theorem starLeZMod (hW : PrimeZModCondition_10) (hU : PrimeZModCondition_8) (hp : corollariesInProof_4 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ^ 2 ≤
      arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => zModExp_2 d τ x with ht
  set t' : ZMod p → ℂ := fun x => zModExp_2 d' τ x with ht'
  set powBoundCastInjective := elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have hPBound : 5 ≤ p := pBound_12 hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have hHPBoundIdentity := hW p ρ hPBound hρ g t t'
  have hUdImpl := (hU p d τ hp hτ).2 hy
  have aBInProof := (hU p d' τ hp hτ).2 hy
  refine hHPBoundIdentity.trans ?_
  have hs : 0 ≤ arithmeticInProof_14 t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ arithmeticInProof_14 t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ arithmeticInProof_14 t * arithmeticInProof_14 t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖starRingEndInProof_2 t (v 1) (v 0)‖ * ‖starRingEndInProof_2 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      arithmeticInProof_14 t * arithmeticInProof_14 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ powBoundCastInjective.filter (fun v => g.1 *ᵥ v ∈ powBoundCastInjective) then 1 else 0) := by
    intro v
    have hClosedBallMembership : 0 ≤ ‖starRingEndInProof_2 t (v 1) (v 0)‖ := norm_nonneg _
    have hY0Impl : 0 ≤ ‖starRingEndInProof_2 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := normBoundInProof_240 t (v 1) (v 0)
    have hYLeS := normBoundInProof_240 t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ powBoundCastInjective.filter (fun v => g.1 *ᵥ v ∈ powBoundCastInjective) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : arithmeticInProof_14 t * arithmeticInProof_14 t' * (1 / (p : ℝ) ^ 9) ≤
        arithmeticInProof_14 t * arithmeticInProof_14 t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ powBoundCastInjective.filter (fun v => g.1 *ᵥ v ∈ powBoundCastInjective) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases hUdImpl (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ arithmeticInProof_14 t / (p : ℝ) ^ 9 * arithmeticInProof_14 t' := mul_le_mul hX hYLeS hY0Impl (by positivity)
        _ = _ := by ring
    rcases aBInProof ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', h1Impl, h0Impl, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ arithmeticInProof_14 t * (arithmeticInProof_14 t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY hY0Impl hs
        _ = _ := by ring
    have hvImpl : v ∈ powBoundCastInjective := vMembership_28 h1 h0 ha hb hp2
    have hgvImpl : g.1 *ᵥ v ∈ powBoundCastInjective := vMembership_28 h1Impl h0Impl ha' hb' hp2
    simp only [Finset.mem_filter, hvImpl, hgvImpl, and_self, ↓reduceIte]
    calc _ ≤ arithmeticInProof_14 t * arithmeticInProof_14 t' := mul_le_mul hXs hYLeS hY0Impl hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, arithmeticInProof_14 t * arithmeticInProof_14 t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ powBoundCastInjective.filter (fun v => g.1 *ᵥ v ∈ powBoundCastInjective) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end BilinMapToQuadraticMapTheory

end CorollariesCondition_23

end Corollaries
