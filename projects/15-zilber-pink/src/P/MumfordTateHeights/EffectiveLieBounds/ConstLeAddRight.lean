import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.MumfordTateHeights.EffectiveLieBounds.PolyAdjugate
set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
variable {i j k R a : ℕ} {α β : Type}
theorem aBound_11 (hR : ContainsSpecialLinearImpl R) (h : Le 99 (E 0 R) a) : a ≤ iteratedTower 99 R := h hR
namespace Le
theorem succPos (h : a ≤ R) : Le j (E k R) a := subInProof_2 (cardLeMinpoly k h)
theorem primrecGtUnpair_3 (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := subInProof_2 (up h hik)
theorem cardInProof_13 {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.lamInProof_2 (by convert (Fintype.card_fin a).le)
theorem cardInProof_14 [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').lamInProof_2 (by convert Fintype.card_sum.le)
theorem cardInProof_16 [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').lamInProof_2 (by convert (Fintype.card_prod α β).le)
theorem cardInProof_17 [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) ackBound).lamInProof_2 (by convert Fintype.card_option.le)
theorem cardInProof_15 [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.lamInProof_2 (Fintype.card_subtype_le p)
theorem cardInProof_12 [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).lamInProof_2 (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem addBound_13 {b b' c y B : ℕ} {x A : ℝ} (hb : ContainsSpecialLinearImpl b') (h1 : b ≤ b') (h2 : c ≤ b') (A0Impl : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ A0Impl (Nat.le_ceil A) c
  have hR : ContainsSpecialLinearImpl (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := integralBoundEqMin hR ((Le.subInProof_2 (h1.trans (Nat.le_add_right _ _))).add
    ((Le.subInProof_2 (Nat.le_add_left _ _)).pow (Le.subInProof_2 (h2.trans (Nat.le_add_right _ _)))))
  refine polynomialIdentity_2 hR ((Le.subInProof_2 ?_).add (Le.subInProof_2 (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← addIdentity_3]
  exact hB.trans (stepIffWIdentityLe j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end SiegelOptimalBounds

namespace OptimalSubvarieties
def ElimInlCondition_2 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace ElimInlCondition_2
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem matrixAckMembership (h : ElimInlCondition_2 c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : ElimInlCondition_2 a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem ackMembership : ElimInlCondition_2 1 fun _ => 1 := by simpa using const 1
theorem starIdentity : ElimInlCondition_2 2 fun _ => 2 := by simpa using const 2
theorem idImpl : ElimInlCondition_2 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : ElimInlCondition_2 c f) (h' : ElimInlCondition_2 c' f') : ElimInlCondition_2 (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : ElimInlCondition_2 c f) (h' : ElimInlCondition_2 c' f') : ElimInlCondition_2 (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : ElimInlCondition_2 c f) (n : ℕ) : ElimInlCondition_2 (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end ElimInlCondition_2
def ConstLtTwoPowSelfCondition (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace ConstLtTwoPowSelfCondition
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem matrixAckMembership (x : ConstLtTwoPowSelfCondition a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : ConstLtTwoPowSelfCondition k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem idImpl : ConstLtTwoPowSelfCondition 1 fun W => W := fun _ _ => by simp
theorem mul (x : ConstLtTwoPowSelfCondition a f) (y : ConstLtTwoPowSelfCondition b h) : ConstLtTwoPowSelfCondition (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : ConstLtTwoPowSelfCondition a f) (y : ConstLtTwoPowSelfCondition b h) : ConstLtTwoPowSelfCondition (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : ConstLtTwoPowSelfCondition a f) (k : ℕ) : ConstLtTwoPowSelfCondition (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end ConstLtTwoPowSelfCondition
def MonoPowLePowRightCondition (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace MonoPowLePowRightCondition
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem matrixAckMembership (x : MonoPowLePowRightCondition a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : MonoPowLePowRightCondition a f) (y : a ≤ b) : MonoPowLePowRightCondition b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : MonoPowLePowRightCondition c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem idImpl : MonoPowLePowRightCondition 1 fun N => N := fun N => by simp
theorem mul (x : MonoPowLePowRightCondition a f) (y : MonoPowLePowRightCondition b h) : MonoPowLePowRightCondition (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : MonoPowLePowRightCondition a f) (y : MonoPowLePowRightCondition b h) : MonoPowLePowRightCondition (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : MonoPowLePowRightCondition a f) (k : ℕ) : MonoPowLePowRightCondition (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : MonoPowLePowRightCondition a f) (y : MonoPowLePowRightCondition b h) : MonoPowLePowRightCondition ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem valuationLePow (κ : Type) [Fintype κ] : MonoPowLePowRightCondition ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (PolynomialBounds.valuationLePow κ) :=
  (const _).mul ((idImpl.add (const 1)).pow _)
theorem cardFactorial (κ : Type) [Fintype κ] : MonoPowLePowRightCondition ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (PolynomialBounds.cardFactorial κ) := (valuationLePow κ).comp ((const _).mul (idImpl.mul idImpl))
end MonoPowLePowRightCondition
end OptimalSubvarieties
