def totalsum : Nat → Nat
| 0 => 0
| n+1 => totalsum n + (n + 1)

theorem plus_one_rule (n : Nat) : n + 1 = Nat.succ n := by
  rfl

theorem double_it (x : Nat) : 2 * (x + 1) = (x + 1) + (x + 1) := by
  calc
    2 * (x + 1) = (1 + 1) * (x + 1) := by rfl
    _ = 1 * (x + 1) + 1 * (x + 1) := by rw [Nat.add_mul]
    _ = (x + 1) + (x + 1) := by simp

theorem check_three: totalsum 3 = 6 := by
  calc
    totalsum 3 = totalsum 2 + 3 := by rfl
    _ = (totalsum 1 + 2) + 3 := by rfl
    _ = ((totalsum 0 + 1) + 2) + 3 := by rfl
    _ = ((0 +1) + 2) + 3 := by rfl
    _ = 6 := by rfl

theorem check_four: totalsum 4 = 10 := by
  calc
    totalsum 4 = totalsum 3 + 4 := by rfl
    _ = (totalsum 2 + 3) + 4 := by rfl
    _ = ((totalsum 1 + 2) + 3) + 4 := by rfl
    _ = (((totalsum 0 + 1) + 2) + 3) + 4 := by rfl
    _ = (((0 + 1) + 2) + 3) + 4 := by rfl
    _ = 10 := by rfl

theorem sum_rule (n : Nat) : 2 * totalsum n = n * (n + 1) := by
  induction n with
  | zero =>
    calc
      2 * totalsum 0 = 2 * 0 := by rw [totalsum]
      _ = 0 := by rw [Nat.mul_zero]
    | succ prev step =>
    have def_n : totalsum (prev + 1) =totalsum prev + (prev + 1) := by rfl
    calc
      2 * totalsum (prev + 1) = 2 * (totalsum prev + (prev + 1)) := by rw [def_n]
      _ = 2 * totalsum prev + 2 * (prev + 1) := by rw [Nat.left_distrib]
      _ = prev * (prev + 1) + 2 * (prev + 1) := by rw [step]
      _ = (prev + 2) * (prev + 1) := by rw [Nat.add_mul]
      _ = (prev + 1) * (prev + 2) := by rw [Nat.mul_comm]
      _ = (prev + 1) * (prev + 1 +1) := by rfl

theorem switch_add (a b : Nat) : a + b = b + a := by rw [Nat.add_comm]

theorem add_zero (val : Nat) : val + 0 = val := by
  induction val with
  | zero => rfl
  | succ d prev_step =>
    calc
      (d+1) + 0 = (d + 0) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 0]
      _ = d + 1 := by rw [prev_step]

theorem zero_plus (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ d prev_step =>
    calc
      0 + (d + 1) = (0 + d) + 1 := by rw [Nat.add_assoc]
      _ = d + 1 := by rw [prev_step]

theorem times_one (n : Nat) : n * 1 = n := by rw [Nat.mul_one]

theorem one_times (n : Nat) : 1 * n = n := by rw [Nat.one_mul]

theorem double_up (a : Nat) : a + a = 2 * a := by
  calc
    a +a = 1 * a + 1 * a := by simp
    _ = (1 + 1) * a := by rw [Nat.add_mul]
    _ = 2 * a := by rfl

theorem plus_zeron (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ d prev_step =>
    calc
      (d + 1) + 0 = (d + 0) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 0]
      _ = d + 1 := by rw [prev_step]

theorem check_two : totalsum 2 = 3 := by simp [totalsum]

theorem not_zero (n : Nat) : Nat.succ n ≠ 0 := by
  simp

theorem plus_one (n : Nat) : n + 1 = Nat.succ n := by rfl

theorem mult_zero (n : Nat) : n * 0 = 0 := by rw [Nat.mul_zero]

theorem zero_mult (n : Nat) : 0 * n = 0 := by rw [Nat.zero_mul]

theorem regroup (x y z : Nat) :x + (y + z) = (x + y) + z := by rw [Nat.add_assoc]

theorem small_test : totalsum 1 = 1 := by simp [totalsum]

theorem add_one_alt (n : Nat) : n + 1 = 1 + n := by rw [Nat.add_comm]

theorem mul_comm_test (a b : Nat) : a * b = b * a := by rw [Nat.mul_comm]

theorem pre_final_check : totalsum 4 = 10 := by simp [totalsum]

theorem final_check : 2 * totalsum 4 = 4 * (4 + 1) := by rw [sum_rule]
