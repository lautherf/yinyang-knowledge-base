/-
  阴阳五行的最小形式化
  ------------------------------------------------------------
  目的不是"证明阴阳是对的"（那不可能），
  而是划出一条线：**哪些部分能被机器检验，哪些不能。**

  编译器：Lean 4.8.0（无 Mathlib 依赖，纯 core）
  文件名：YinYangWuXing.lean
-/

/-! ## 一、阴阳：最小的二元结构

    这里能验证的只有两件事：
    1. 反两次回到自身（互根的最弱版本）
    2. 只有两个元素（二分法穷尽了论域）

    不能验证的：为什么"热"归阳而不是阴——那是经验约定。
-/

inductive YinYang where
  | yin
  | yang
  deriving DecidableEq, Repr

namespace YinYang

/-- 阴阳互反：唯一可能的非平凡自映射 -/
def neg : YinYang → YinYang
  | yin  => yang
  | yang => yin

/-- 反两次回到自身 -/
@[simp] theorem neg_neg (a : YinYang) : a.neg.neg = a := by
  cases a <;> rfl

/-- 阴阳互不相等：对立的最弱版本 -/
theorem yin_ne_yang : (yin : YinYang) ≠ yang := by decide

/-- 论域只有这两个元素：二分法是穷举的 -/
theorem only_two (a : YinYang) : a = yin ∨ a = yang := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

end YinYang

/-! ## 二、五行：关系先于节点

    五行的全部内容都在边上。这里证明"边构成两个 5-周期"——
    这是"循环论"的形式表述，它同时也说明了"必然复归"。
-/

inductive WuXing where
  | mu | huo | tu | jin | shui
  deriving DecidableEq, Repr

namespace WuXing

/-- 相生：母生子 -/
def sheng : WuXing → WuXing
  | mu => huo | huo => tu | tu => jin | jin => shui | shui => mu

/-- 相克：所胜克所不胜 -/
def ke : WuXing → WuXing
  | mu => tu | tu => shui | shui => huo | huo => jin | jin => mu

/-- 生环周期为 5：五步回到原点 -/
theorem sheng_period_five (x : WuXing) :
    sheng (sheng (sheng (sheng (sheng x)))) = x := by
  cases x <;> rfl

/-- 克环周期为 5 -/
theorem ke_period_five (x : WuXing) :
    ke (ke (ke (ke (ke x)))) = x := by
  cases x <;> rfl

/-- 生一步不回自身：周期恰为 5 而非 1（不是自环） -/
theorem sheng_moves (x : WuXing) : sheng x ≠ x := by
  cases x <;> decide

/-- 生与克是两条不同的边：网络的表达力来自"有两个环" -/
theorem sheng_ne_ke (x : WuXing) : sheng x ≠ ke x := by
  cases x <;> decide

/-- 周期恰为 5（不是 1、2、3、4）：五行不可能一步就归位 -/
theorem sheng_two_ne (x : WuXing) : sheng (sheng x) ≠ x := by
  cases x <;> decide

theorem sheng_three_ne (x : WuXing) : sheng (sheng (sheng x)) ≠ x := by
  cases x <;> decide

theorem sheng_four_ne (x : WuXing) : sheng (sheng (sheng (sheng x))) ≠ x := by
  cases x <;> decide

/-- ★ 关键发现：**克 = 生的两步**。
    生环与克环在图上看着是"两个错位的五边形"，
    但在代数上它们是同一个 Z/5 的两次幂：ke = sheng² -/
theorem ke_eq_sheng_sheng (x : WuXing) : ke x = sheng (sheng x) := by
  cases x <;> rfl

/-- 由上式立刻得到：生与克可交换（不是两条独立的边） -/
theorem sheng_ke_comm (x : WuXing) : sheng (ke x) = ke (sheng x) := by
  cases x <;> rfl

end WuXing

/-! ## 三、八卦 = 3 bit（可计算部分）

    初爻（自下而上第一爻）为最高位，阳 = 1，阴 = 0。
    于是先天八卦次序恰是 7,6,5,4,3,2,1,0 —— 二进制计数的倒序。
-/

/-- 三爻，索引 0 为初爻（自下而上） -/
def Gua := Fin 3 → Bool

namespace Gua

/-- 把卦读成 3 位二进制数（初爻为最高位） -/
def toNat (g : Gua) : Nat :=
  4 * (g 0).toNat + 2 * (g 1).toNat + (g 2).toNat

/-- 乾 ☰ 三阳 -/
def qian : Gua := fun _ => true
/-- 坤 ☷ 三阴 -/
def kun : Gua := fun _ => false
/-- 震 ☳ 初爻阳，上二爻阴 -/
def zhen : Gua := fun i => decide (i = 0)
/-- 巽 ☴ 初爻阴，上二爻阳 -/
def xun : Gua := fun i => decide (i ≠ 0)
/-- 坎 ☵ 中爻阳，上下阴 -/
def kan : Gua := fun i => decide (i = 1)
/-- 离 ☲ 中爻阴，上下阳 -/
def li : Gua := fun i => decide (i ≠ 1)
/-- 艮 ☶ 上爻阳，下二爻阴 -/
def gen : Gua := fun i => decide (i = 2)
/-- 兑 ☱ 上爻阴，下二爻阳 -/
def dui : Gua := fun i => decide (i ≠ 2)

end Gua

open Gua in
/-- 先天八卦次序 = 二进制 7..0 -/
def xianTian : List Nat :=
  [toNat qian, toNat dui, toNat li, toNat zhen,
   toNat xun, toNat kan, toNat gen, toNat kun]

#eval xianTian

/-! ## 四、边界：哪些东西 Lean 帮不上

    下面这些是**建模选择**，不是定理。
    Lean 只能把它们当参数（parameter / axiom）传进来，
    无法替你判断该不该这么设：

      · 「肝属木」            —— 归类约定
      · 「春属木」            —— 归类约定
      · 「木克土」适用于人体   —— 跨域映射
      · 「所有事物都符合五行」 —— 全称断言，无指称内容

    一旦把这些写死成公理，系统就从"什么都能套"
    变成"只能套这一种"——这正是精度与迁移的权衡。
-/
