import P.ExplicitAbelianVarieties.GoodReduction.PresheafMemLocalRing
import P.ExplicitAbelianVarieties.GoodReduction.Isomorphic

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ}
    {z : FinInProof (Fin h)}
  {v w : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h)} {A : ValuationSubring ℂ}

theorem GeneratesInProof.presheafMemLocalRing {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : GeneratesInProof R x ν) (q : ∀ i,
    x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure AdjointSymSquareLeOfNsmulLeNsmulData : Prop where
  left : ComplexMatrixIntegralComplexData W v
  right : ComplexMatrixIntegralComplexData W w
  adjoint : ∀ a c, explicitBounds (w a) c = explicitBounds a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace AdjointSymSquareLeOfNsmulLeNsmulData

theorem symm (p : AdjointSymSquareLeOfNsmulLeNsmulData n W v w) : AdjointSymSquareLeOfNsmulLeNsmulData n W w v := by
  have adj (a c) : explicitBounds (v a) c = explicitBounds a (w c) := by
    rw [dotProductCommEq, ← p.adjoint, ← dotProductCommEq]
  refine ⟨p.right, p.left, adj, fun a => xEqZ_3 fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, mulIdentity_255, mulIdentity_189,
    p.adjoint]

theorem addEqPow_60 (p : AdjointSymSquareLeOfNsmulLeNsmulData n W v w) (m : ℕ) (a c) :
    explicitBounds ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * explicitBounds
      (v a) (v c) = (n + m) ^ 2 * explicitBounds a c := by
  have sub (a b c : FinInProof (Fin h)) :
    explicitBounds (a - b) c = explicitBounds a c - explicitBounds b c ∧
    explicitBounds c (a - b) = explicitBounds c a - explicitBounds c b := by
    constructor <;> simp [explicitBounds] <;> ring
  simp only [sub, mulIdentity_255, mulIdentity_189, p.adjoint, p.square,
    ← p.symm.adjoint a]
  push_cast
  ring

theorem presheafMemLocalRing [IsLocalRing R] (p : AdjointSymSquareLeOfNsmulLeNsmulData n W v w) (hW : IsSymmPosDefCondition W)
    (b : GeneratesIntermediateFieldCondition r W κ R) (hr : 2 ≤ r) {B G}
    (hG : MvPolynomialIsHomogeneousCondition_5 W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c =
      (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * explicitBounds (v a) (v a') + c * explicitBounds a a')
    (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) (l) :
    intermediateFieldInProof_18 W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).symGtPow_3 hW b (by omega) (n + m) l).mul hG).presheafMemLocalRing hW b hr ht
    (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.addEqPow_60 m a a')).trans (by push_cast; ring)) hz

end AdjointSymSquareLeOfNsmulLeNsmulData

theorem evenInProof_2 {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add,
      ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem hasStrictFDerivAtIdentity (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ,
      f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x =>
    if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : GeneratesIntermediateFieldCondition r W κ A.toSubring) (hW : IsSymmPosDefCondition W) (hr : 2 ≤ r)
include b hW hr

theorem GeneratesIntermediateFieldCondition.generatesEqP (z) :
    ∃ l, GeneratesInProof A.toSubring (intermediateFieldInProof_18 W κ (r ^ 2) z) (intermediateFieldInProof_18 W κ
      (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : FactorialCarrier (Fin h) (r ^ 2) =>
    A.valuation (intermediateFieldInProof_18 W κ (r ^ 2) z (valuationInteger c))
  choose u hu d hd using b.dEqNatDegree hW r₀.out
  have c₀ : intermediateFieldInProof_18 W κ (r ^ 2) z (valuationInteger c) ≠ 0 :=
    fun o => (b.aevalIdentity_40 hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨valuationInteger c, c₀, fun l => ?_, valuationInteger c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem AdjointSymSquareLeOfNsmulLeNsmulData.powDistinct (p : AdjointSymSquareLeOfNsmulLeNsmulData n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0)
    (hm : n + m = r ^ j)
    (fix : v z = z) (hz : GeneratesInProof A.toSubring (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) :
    ∃ l, intermediateFieldInProof_18 W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (intermediateFieldInProof_18 W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈
        A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.generatesEqP hW hr
  obtain ⟨logLeNatAbs, two, pow⟩ := hasStrictFDerivAtIdentity A
  obtain ⟨f, hf⟩ :
    ∃ f : FinInProof (Fin h) → _, ∀ {z ν}, GeneratesInProof A.toSubring (intermediateFieldInProof_18 W κ (r ^ 2) z) ν →
      logLeNatAbs ν = f z :=
        ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.presheafMemLocalRing (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : GeneratesInProof A.toSubring (intermediateFieldInProof_18 W κ (r ^ 2) x) ξ)
      (b : GeneratesInProof A.toSubring (intermediateFieldInProof_18 W κ (r ^ 2) y) η)
      (c : GeneratesInProof A.toSubring (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔
        k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.generatesEqPow hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e,
      (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : AdjointSymSquareLeOfNsmulLeNsmulData n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine addEqPow_6 law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x =>
      p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.presheafMemLocalRing (m := 0) hW b hr ((mulVecDotProduct_3.symGtPow_3 hW b r₀ 1 (l x)).pow c)
      (evenInProof_2 hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by
      rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.presheafMemLocalRing hW b hr ((p.right.symGtPow hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using evenInProof_2 sq) sq (fun a a' => by
      simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using addEqPow_11 law 0 0 z z
    simpa [show v (w z) = n • z by
      simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using addEqPow_11 law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by
    omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ}
    {Γ : Subgroup (RingAut ℂ)}
  {X : SubgroupRingAutMatrixActionData g k Γ} {N Q' : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin h)}
    {Q : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin g)} {a : FinInProof (Fin g)}

theorem GeneratesInProof.mono {ι : Type} {x : ι → ℂ} (p : GeneratesInProof R₀ x ν) (le : R₀ ≤ R) :
    GeneratesInProof R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction.presheafMemLocalRing [IsLocalRing R] (e : X.MatrixMatrixConditionRetractAction W N Q' Q q n)
    (b : GeneratesIntermediateFieldCondition r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : FinInProof (Fin g) →
      ℂ} (hF : ActionCondition X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.IntegralAtImpl r R F) (ha : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := valuationIdentity_28 R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.symIdentity_15
  have p : AdjointSymSquareLeOfNsmulLeNsmulData n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.powDistinct (b.mono le) e.pNeEval hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨measureInProof_22, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.symGtPow e.pNeEval b r₀ i
  have one := p.presheafMemLocalRing e.pNeEval b hr (form.pow (2 * (d + (c + 1)))) (by
    simpa using evenInProof_2 sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.presheafMemLocalRing e.pNeEval b hr ((form.pow (2 * (c + 1))).mul (e.symGtPow_2 r₀ hF int))
    (by simpa using evenInProof_2 sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by
    positivity), Nat.cast_smul_eq_nsmul] at two
  generalize intermediateFieldInProof_18 W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize intermediateFieldInProof_18 W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) measureInProof_22
  generalize ν ^ (r ^ (n + d)) ^ 2 = s at s₀ inv one two
  have unit := dom (y * ν ^ (4 * (d + (c + 1))) / s) (by
    convert R.mul_mem one (R.pow_mem hi (4 * (d + (c + 1)))) using 1
    rw [div_pow]
    field_simp
    ring) (inv_div _ s ▸ inv)
  convert R.mul_mem (R.mul_mem two (R.pow_mem hi (4 * (c + 1)))) unit using 1
  rw [div_pow]
  field_simp
  ring

theorem basisSuccPredEqOfPos (hr : 2 ≤ r) : MatrixSubringCondition_11 r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := intermediateFieldInProof_18 W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i,
    c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.kerGt b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.genInProof _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : GeneratesInProof S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S :=
        hd ▸ e.presheafMemLocalRing (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : GeneratesInProof R (ψ · a) μ) : ∃ ν, GeneratesInProof R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := valuationIdentity_28 R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).generatesEqP e.pNeEval hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').presheafMemLocalRing
      (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).generatesEqPow e.pNeEval hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨mvPolynomialInProof_1018, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := powDistinct hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ mvPolynomialInProof_1018))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ mvPolynomialInProof_1018, bound le k, i, (div_ne_zero_iff.1 i₀).1,
      inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.presheafMemLocalRing (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end ExplicitAbelianVarieties

end
