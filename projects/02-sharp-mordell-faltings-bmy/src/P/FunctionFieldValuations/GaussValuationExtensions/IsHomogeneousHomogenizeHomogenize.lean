import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
open Polynomial

variable {k : Type} [Field k] {d : ℕ}

def hvImpl (n : ℕ) : (Fin d → k[X]) →ₗ[k] (Fin d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun a => (homogenizeLM n).comp (LinearMap.proj a)

theorem homogenizeIdentity (n : ℕ) (v : Fin d → k[X]) (a : Fin d) : hvImpl n v a = (v a).homogenize n := rfl

def homogeneousComponentEqBind (n : ℕ) : (Fin d → MvPolynomial (Fin 2) k) →ₗ[k] (Fin d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun a => (MvPolynomial.homogeneousComponent n).comp (LinearMap.proj a)

theorem mvPolynomialIdentity_625 (n : ℕ) (v : Fin d → MvPolynomial (Fin 2) k) (a : Fin d) :
    homogeneousComponentEqBind n v a = MvPolynomial.homogeneousComponent n (v a) := rfl

def gMemIdeal : (Fin d → k[X]) →ₗ[k] (Fin d → k[X]) :=
  LinearMap.pi fun a => (LinearMap.mulLeft k (X : k[X])).comp (LinearMap.proj a)

theorem arithmeticEq_31 (v : Fin d → k[X]) : gMemIdeal v = (X : k[X]) • v := rfl

theorem mvPolynomialHomogeneousComponentEqEq (n : ℕ) (v : Fin d → k[X]) : homogeneousComponentEqBind n (hvImpl n v) = hvImpl n v :=
  funext fun _ => MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_homogenize _)

theorem uEqV_18 {n : ℕ} {u v : Fin d → k[X]} (hu : ∀ a, (u a).natDegree ≤ n) (hv' : ∀ a, (v a).natDegree ≤ n)
    (e : hvImpl n u = hvImpl n v) : u = v := funext fun a => by
  have h := congrFun e a
  rw [homogenizeIdentity, homogenizeIdentity, ← sub_eq_zero, ← homogenize_sub,
    homogenize_eq_zero_iff (by simpa using natDegree_sub_le_of_le (hu a) (hv' a))] at h
  exact sub_eq_zero.1 h

theorem mvPolynomialEqPow_15 (N m : ℕ) (u : Fin 2 →₀ ℕ) (r : k) (w : Fin d → k[X]) (hw : ∀ a, (w a).natDegree ≤ m) :
    homogeneousComponentEqBind N (MvPolynomial.monomial u r • hvImpl m w) =
      if N = u 0 + u 1 + m then r • hvImpl N ((X : k[X]) ^ u 0 • w) else 0 := by
  have e : ∀ a, MvPolynomial.monomial u r * (w a).homogenize m =
      MvPolynomial.C r * (((X : k[X]) ^ u 0 * w a).homogenize (u 0 + u 1 + m)) := fun a => by
    rw [homogenize_mul _ _ ((natDegree_X_pow_le _).trans (Nat.le_add_right _ (u 1))) (hw a),
      homogenize_X_pow (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    ring
  split_ifs with hN
  · funext a
    rw [mvPolynomialIdentity_625, Pi.smul_apply, smul_eq_mul, homogenizeIdentity, e, MvPolynomial.homogeneousComponent_C_mul, ← hN,
      MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_homogenize _), Pi.smul_apply, homogenizeIdentity,
      MvPolynomial.C_mul']
    rfl
  · funext a
    rw [mvPolynomialIdentity_625, Pi.smul_apply, smul_eq_mul, homogenizeIdentity, e, MvPolynomial.homogeneousComponent_C_mul,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_homogenize _),
      ite_eq_right_iff.2 (fun h => absurd h hN), mul_zero]
    rfl

variable {C : ℕ} (T : ℕ → Submodule k (Fin d → k[X]))

theorem mvPowerSeries_8 (endInProof_9 : ∀ n, ∀ v ∈ T n, (X : k[X]) • v ∈ T (n + 1)) {m : ℕ} {w : Fin d → k[X]} (hw : w ∈ T m) :
    ∀ i, (X : k[X]) ^ i • w ∈ T (m + i)
  | 0 => by simpa using hw
  | i + 1 => by rw [pow_succ', mul_smul, ← add_assoc]; exact endInProof_9 _ _ (mvPowerSeries_8 endInProof_9 hw i)

theorem submoduleIdentity (deg : ∀ n, ∀ v ∈ T n, ∀ a, (v a).natDegree ≤ n + C) (mono : ∀ n, T n ≤ T (n + 1))
    (endInProof_9 : ∀ n, ∀ v ∈ T n, (X : k[X]) • v ∈ T (n + 1)) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ v ∈ T (n + 1), ∃ a ∈ T n, ∃ b ∈ T n, v = a + (X : k[X]) • b := by
  classical
  have mono' : ∀ {m n}, m ≤ n → T m ≤ T n := fun h => monotone_nat_of_le_succ mono h
  set S : Set (Fin d → MvPolynomial (Fin 2) k) := ⋃ n, hvImpl (n + C) '' (T n) with hS
  obtain ⟨s, hs, hspanImpl⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin 2) k) S))
  have hmem : ∀ z ∈ S, ∃ m, ∃ w ∈ T m, hvImpl (m + C) w = z := fun z hz => by
    obtain ⟨m, w, hw, e⟩ := Set.mem_iUnion.1 hz
    exact ⟨m, w, hw, e⟩
  let μ : (Fin d → MvPolynomial (Fin 2) k) → ℕ := fun z => if h : z ∈ S then (hmem z h).choose else 0
  refine ⟨s.sup μ, fun n hn v hv' => ?_⟩
  set U := T n ⊔ (T n).map (gMemIdeal (k := k) (d := d)) with hU
  set M := U.map (hvImpl (n + 1 + C)) with hM
  have finsuppSingle_2 : ∀ m w, w ∈ T m → m ≤ n → ∀ i j, i + j + m = n + 1 → (X : k[X]) ^ i • w ∈ U := by
    intro m w hw hmn i j hij
    rcases i with _ | i
    · rw [pow_zero, one_smul]; exact Submodule.mem_sup_left (mono' (by omega) hw)
    · refine Submodule.mem_sup_right (Submodule.mem_map.2 ⟨(X : k[X]) ^ i • w, mono' (by omega) (mvPowerSeries_8 T endInProof_9 hw i), ?_⟩)
      rw [arithmeticEq_31, pow_succ', mul_smul]
  have key : ∀ z ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set _), ∀ c : MvPolynomial (Fin 2) k,
      homogeneousComponentEqBind (n + 1 + C) (c • z) ∈ M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have hCoeffMemS : z ∈ S := hs hz
      obtain ⟨hw, e⟩ := (hmem z hCoeffMemS).choose_spec.choose_spec
      set m := (hmem z hCoeffMemS).choose
      have hm : m ≤ n := le_trans (by simpa [μ, hCoeffMemS] using Finset.le_sup (f := μ) hz) hn
      intro c
      induction c using MvPolynomial.induction_on' with
      | monomial u r =>
        rw [← e, mvPolynomialEqPow_15 _ _ _ _ _ (deg m _ hw)]
        split_ifs with hN
        · exact M.smul_mem r (Submodule.mem_map_of_mem (finsuppSingle_2 m _ hw hm (u 0) (u 1) (by omega)))
        · exact M.zero_mem
      | add p q hp hq => rw [add_smul, map_add]; exact M.add_mem hp hq
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact M.add_mem (hx c) (hy c)
    | smul c' x _ hx => intro c; rw [smul_smul]; exact hx _
  have h1 : hvImpl (n + 1 + C) v ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set _) :=
    hspanImpl ▸ Submodule.subset_span (Set.mem_iUnion.2 ⟨n + 1, v, hv', rfl⟩)
  have h2 := key _ h1 1
  rw [one_smul, mvPolynomialHomogeneousComponentEqEq] at h2
  obtain ⟨u, hu, e⟩ := Submodule.mem_map.1 h2
  have hNatDegreeEqBy_22 : ∀ u ∈ U, ∀ a, (u a).natDegree ≤ n + 1 + C := by
    intro u hu a
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hz
    rw [Pi.add_apply, arithmeticEq_31, Pi.smul_apply, smul_eq_mul]
    refine natDegree_add_le_of_degree_le (by have := deg n y hy a; omega) ?_
    refine (natDegree_mul_le).trans ?_
    have := deg n b hb a
    have := natDegree_X_le (R := k)
    omega
  obtain rfl := uEqV_18 (hNatDegreeEqBy_22 u hu) (fun a => by have := deg (n + 1) v hv' a; omega) e
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hz
  exact ⟨a, ha, b, hb, by rw [arithmeticEq_31]⟩

end Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
