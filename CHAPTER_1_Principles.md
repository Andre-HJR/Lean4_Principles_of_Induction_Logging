# 第 1 章 基本电磁定律与麦克斯韦方程 —— 公理、定义、定理整理

> **来源**：A. A. Kaufman, Yu. A. Dashevsky, *Principles of Induction Logging*,
> Methods in Geochemistry and Geophysics 38, Elsevier, 2003, Chapter 1:
> *Basic electromagnetic laws and Maxwell's equations*（原书 pp. 5–117）。
>
> **整理原则**：按“公理/基本假设 → 定义 → 由公理导出的定理与公式 → 典型场与响应”的顺序整理；
> 公式编号沿用原书 Eq. (1.x)，以便与原文及 Lean 4 形式化文件逐条对照。
> 原书用 $\delta$（OCR 亦作 $S$）表示体电荷密度、用 $\Sigma$（OCR 亦作 $E$）表示面电荷密度；
> 本文统一写作 $\rho$（体电荷密度）、$\sigma$（面电荷密度）、$\lambda$（线电荷密度），
> 电导率写作 $\gamma$ 以避免与面电荷密度 $\sigma$ 混淆（原书用 $\sigma$），电阻率写作 $\rho_{\rm res}=1/\gamma$。
> 与 Lean 文件对照时请以公式编号为准。

---

## 0. 符号、常量与单位约定

| 符号 | 含义 | 单位 / 说明 |
|---|---|---|
| $q,\ a,\ p$ | 空间点（源点 / 场点 / 积分变量点） | $\mathbb{R}^3$ |
| $\mathbf L_{qa}=\mathbf a-\mathbf q$ | 由 $q$ 指向 $a$ 的位移矢量 | m |
| $L_{qa}=\lvert\mathbf L_{qa}\rvert$ | 两点距离 | m |
| $\mathbf L^0_{qa}=\mathbf L_{qa}/L_{qa}$ | 单位矢量 | — |
| $e,\ de(q)$ | 电荷量 / 位于 $q$ 的元电荷 | C |
| $\rho(q)$ | 体电荷密度 | $\mathrm{C\,m^{-3}}$ |
| $\sigma(q)$ | 面电荷密度 | $\mathrm{C\,m^{-2}}$ |
| $\lambda(q)$ | 线电荷密度 | $\mathrm{C\,m^{-1}}$ |
| $\mathbf E$ | 电场强度 | $\mathrm{V\,m^{-1}}$ |
| $\mathbf H$ | 磁场强度 | $\mathrm{A\,m^{-1}}$ |
| $\mathbf D$ | 电位移矢量 | $\mathrm{C\,m^{-2}}$ |
| $\mathbf B$ | 磁感应强度 | T（$\mathrm{V\,s\,m^{-2}}$） |
| $\mathbf j,\ \mathbf i$ | 体电流密度 / 面电流密度 | $\mathrm{A\,m^{-2}}$ / $\mathrm{A\,m^{-1}}$ |
| $I$ | 电流 | A |
| $U$ | 电势（标量势） | V |
| $V$ | 电压 / 电动势 | V |
| $\mathbf A$ | 矢量势（磁矢势、电型矢量势） | $\mathrm{Wb\,m^{-1}}$ |
| $\mathbf A^*$ | 磁型矢量势 | — |
| $\varepsilon_0$ | 真空介电常数 | $\varepsilon_0=\dfrac{1}{36\pi}\times10^{-9}\ \mathrm{F\,m^{-1}}$ |
| $\mu_0$ | 真空磁导率 | $\mu_0=4\pi\times10^{-7}\ \mathrm{H\,m^{-1}}$ |
| $k=\dfrac1{4\pi\varepsilon_0}$ | 库仑常数 | $\approx 9\times10^9\ \mathrm{m\,F^{-1}}$ |
| $\varepsilon,\mu,\gamma$ | 介电常数、磁导率、电导率 | $\rho_{\rm res}=1/\gamma$ |
| $\tau_0=\rho_{\rm res}\varepsilon_0=\varepsilon_0/\gamma$ | 体电荷松弛时间 | s |
| $\tau_{0s}=\dfrac{2\varepsilon_0}{\gamma_1+\gamma_2}$ | 面电荷松弛时间 | s |
| $\tau_0=L/R$ | 细导电环的时间常数 | s |
| $\omega=2\pi f$ | 角频率 | $\mathrm{rad\,s^{-1}}$ |
| $k=\sqrt{i\gamma\mu\omega}$ | 准静态波数 | $\mathrm{m^{-1}}$ |
| $h=(2/\gamma\mu\omega)^{1/2}$ | 趋肤深度 | m |

**约定**

1. 采用 SI 单位制。
2. 界面单位法向 $\mathbf n$ 由“背面/侧面 (1)”指向“正面/侧面 (2)”；法向分量的跳跃定义为
   $E_n^{(2)}-E_n^{(1)}$。
3. 边界上的切向单位矢量 $\mathbf t$、$\mathbf l$ 与 $\mathbf n$ 构成右手系。
4. 积分路径 $L$ 的方向与曲面 $S$ 的法向 $\mathbf d\mathbf S$ 由右手定则联系（Fig. 1.18）。
5. 时间因子采用 $e^{-i\omega t}$ 或 $e^{i\omega t}$ 的约定在原书不同段落中交替出现；
   本文在频域部分明确写出所用约定。

---

## 1. 公理与基本假设（Axioms / Fundamental Postulates）

> 这里的“公理”指原书中作为实验事实或基本假设引入、不再由更基本规律推出的命题。
> 在 Lean 4 形式化中它们不作为 `axiom` 引入，而是建模为**定义/结构/定理假设**：
> 物理定律的数学内容由定义承载，由定律推出的结论则作为定理证明。

### A1. 库仑定律（Coulomb's law，Eqs. 1.4–1.5）

真空中两个元电荷 $de(q)$ 与 $de(a)$ 之间的相互作用力为

$$
d\mathbf F(a)=\frac{1}{4\pi\varepsilon_0}\,
\frac{de(q)\,de(a)}{L_{qa}^{3}}\,\mathbf L_{qa}
=\frac{1}{4\pi\varepsilon_0}\,
\frac{de(q)\,de(a)}{L_{qa}^{2}}\,\mathbf L^0_{qa}. \tag{1.4}
$$

**内容**

- 力与两电荷量之积成正比，与距离平方成反比；
- 同号电荷相斥、异号电荷相吸（Fig. 1.3）；
- 只适用于电荷线度远小于它们之间距离的情形；
- 常数 $\varepsilon_0$ 只依赖真空，与介质无关。

### A2. 叠加原理（Principle of superposition，Eqs. 1.6–1.9）

任意一个电荷对另一个电荷的作用力与是否存在其他电荷无关；因此任意电荷分布的场等于各元电荷单独产生的场的矢量和。对体、面、线、点电荷的一般分布：

$$
\mathbf E(a)=\frac{1}{4\pi\varepsilon_0}
\left[
\int_V \rho(q)\frac{\mathbf L_{qa}}{L_{qa}^3}\,dV
+\int_S \sigma(q)\frac{\mathbf L_{qa}}{L_{qa}^3}\,dS
+\int_L \lambda(q)\frac{\mathbf L_{qa}}{L_{qa}^3}\,dl
+\sum_i e_i\frac{\mathbf L_{q_i a}}{L_{q_i a}^3}
\right]. \tag{1.9}
$$

### A3. 电荷守恒假设（Postulate of conservation of charge，Eqs. 1.131–1.135）

任意闭曲面 $S$ 所围体积 $V$ 内电荷的时间变化率等于穿过 $S$ 的电流通量的负值：

$$
\oint_S \mathbf j\cdot d\mathbf S=-\frac{de}{dt},\qquad e=\int_V \rho\,dV. \tag{1.131}
$$

等价的微分形式、界面形式与集中参数形式见 §3.3。

### A4. 毕奥–萨伐尔定律与安培定律（Biot–Savart & Ampère，Eqs. 1.80–1.85, 1.110–1.111）

恒定电流元 $I\,d\mathbf l$（位于 $p$）在 $a$ 点产生的磁场为

$$
d\mathbf H(a)=\frac{I}{4\pi}\,\frac{d\mathbf l\times\mathbf L_{pa}}{L_{pa}^3}. \tag{1.80}
$$

对体电流、面电流与线电流叠加：

$$
\mathbf H(a)=\frac{1}{4\pi}\int_V
\frac{\mathbf j(p)\times\mathbf L_{pa}}{L_{pa}^3}\,dV
+\frac{1}{4\pi}\int_S
\frac{\mathbf i(p)\times\mathbf L_{pa}}{L_{pa}^3}\,dS
+\frac{1}{4\pi}\sum_k I_k\int_{L_k}
\frac{d\mathbf l\times\mathbf L_{pa}}{L_{pa}^3}. \tag{1.85}
$$

由此导出 $\operatorname{curl}\mathbf H=\mathbf j$ (1.110) 与
$\oint_L\mathbf H\cdot d\mathbf l=I$ (1.111)。

### A5. 欧姆定律与本构关系（Ohm's law & constitutive relations，Eq. 1.65）

$$
\mathbf j=\gamma\mathbf E,\qquad
\mathbf D=\varepsilon\mathbf E,\qquad
\mathbf B=\mu\mathbf H,\qquad
\mathbf E=\mathbf E^{c}+\mathbf E^{\rm other}. \tag{1.65, 1.67}
$$

其中 $\gamma$ 为电导率，$\rho_{\rm res}=1/\gamma$ 为电阻率。
原书在恒定电流情形假设 $\mathbf E=\mathbf E^c$ (1.68)，并指出在一般情形总电场可分为库仑场与感应场 (1.182)。

### A6. 法拉第电磁感应定律（Faraday's law，Eqs. 1.178–1.180）

穿过由闭合回路 $L$ 围成的曲面 $S$ 的磁通量随时间变化时，回路中产生感应电动势

$$
\mathcal E=-\frac{d\psi}{dt},\qquad
\psi=\int_S \mathbf B\cdot d\mathbf S, \tag{1.178}
$$

且

$$
\mathcal E=\oint_L\mathbf E\cdot d\mathbf l
\quad\Longrightarrow\quad
\oint_L\mathbf E\cdot d\mathbf l=-\frac{d}{dt}\int_S\mathbf B\cdot d\mathbf S. \tag{1.180}
$$

### A7. 位移电流假设（Maxwell's displacement current，Eqs. 1.173–1.174）

为消除 $\operatorname{curl}\mathbf H=\mathbf j$ 与电荷守恒
$\operatorname{div}\mathbf j=-\partial\rho/\partial t$ 以及 $\operatorname{div}(\operatorname{curl}\mathbf H)=0$ 的矛盾，
在安培定律右端加入位移电流密度 $\partial\mathbf D/\partial t$：

$$
\operatorname{curl}\mathbf H=\mathbf j+\frac{\partial\mathbf D}{\partial t}. \tag{1.174}
$$

这是麦克斯韦方程组中除库仑、毕奥–萨伐尔、法拉第、电荷守恒与高斯磁定律之外的又一个基本假设。

### A8. 准静态（准平稳）近似（Quasistationary approximation，Eqs. 1.259, 1.261）

当传导电流远大于位移电流、且观测时间（或周期）远大于电磁波传播时间时，可在
(1.174) 中略去 $\partial\mathbf D/\partial t$：

$$
\operatorname{curl}\mathbf H\approx\mathbf j,\qquad
\operatorname{curl}\mathbf E=-\frac{\partial\mathbf B}{\partial t},\qquad
\operatorname{div}\mathbf E=\frac{\rho}{\varepsilon_0},\qquad
\operatorname{div}\mathbf H=0. \tag{1.259}
$$

这是感应测井理论采用的基本近似；此时磁场由传导电流的瞬时值按毕奥–萨伐尔定律决定，
电场则同时由电荷与磁通量变化决定。

---

## 2. 核心定义（Definitions）

### D1. 电荷分布的密度（Eqs. 1.1–1.3）

$$
\rho(q)=\lim_{\Delta V\to 0}\frac{\Delta e}{\Delta V},\qquad
de=\rho\,dV; \tag{1.1}
$$

薄层电荷（厚度 $h\to0$，$\rho h=\sigma$ 保持有限）：

$$
de=\sigma\,dS,\qquad \sigma=\rho h; \tag{1.2}
$$

细棒电荷（截面线度远小于观测距离）：

$$
de=\lambda\,dl; \tag{1.3}
$$

点电荷：全部电荷集中于一个几何点（体密度趋于 $1/h^3$ 型发散）。

### D2. 电场强度（Eq. 1.8）

$$
\mathbf E(a)=\frac{\mathbf F(a)}{de(a)}\quad\text{（单位试验电荷所受的力）}. \tag{1.8}
$$

### D3. 立体角（Eqs. 1.13–1.14）

面元 $d\mathbf S$ 对场点 $a$ 所张的立体角

$$
d\Omega_{aq}=\frac{d\mathbf S\cdot\mathbf L_{aq}}{L_{aq}^3}
=-\frac{d\mathbf S\cdot\mathbf L_{qa}}{L_{qa}^3}; \tag{1.13}
$$

任意曲面 $S$ 所张立体角 $\Omega_a=\int_S d\Omega_{aq}$。闭曲面在场点内侧时为 $4\pi$，在外侧时为 $0$。

### D4. 电通量（Eq. 1.29）

$$
N=\int_S \mathbf E\cdot d\mathbf S=\int_S E\cos(\mathbf E,d\mathbf S)\,dS. \tag{1.29}
$$

### D5. 电压 / 电动势（Eq. 1.40）

沿路径 $L$ 从 $a$ 到 $b$：

$$
V=\int_a^b \mathbf E\cdot d\mathbf l. \tag{1.40}
$$

沿闭路径 $L$ 的积分 $\oint_L\mathbf E\cdot d\mathbf l$ 称为电场环流或电动势 (EMF)。

### D6. 电势（Eqs. 1.51, 1.55–1.56）

对仅由电荷产生的静电场，存在标量函数 $U$ 使得

$$
\mathbf E=-\operatorname{grad}U, \tag{1.51}
$$

并取无穷远处 $U(\infty)=0$：

$$
U(a)=\int_a^\infty \mathbf E\cdot d\mathbf l. \tag{1.56}
$$

### D7. 电流密度、电流、电导率与电阻率（Eqs. 1.65–1.66）

$\mathbf j$ 方向沿电流方向、大小等于单位时间通过单位垂直面积的电荷量；

$$
I=\int_S \mathbf j\cdot d\mathbf S,\qquad \mathbf j=\gamma\mathbf E,\qquad \rho_{\rm res}=1/\gamma. \tag{1.65, 1.66}
$$

### D8. 磁矢势（Eqs. 1.92–1.96）

由 $\operatorname{div}\mathbf H=0$ 引入矢量函数 $\mathbf A$ 使

$$
\mathbf H=\operatorname{curl}\mathbf A, \tag{1.92}
$$

对体电流、面电流和线电流分别有

$$
\mathbf A(a)=\frac1{4\pi}\int_V\frac{\mathbf j(p)}{L_{pa}}\,dV
+\frac1{4\pi}\int_S\frac{\mathbf i(p)}{L_{pa}}\,dS
+\frac1{4\pi}\sum_k I_k\int_{L_k}\frac{d\mathbf l}{L_{pa}}. \tag{1.96}
$$

### D9. 磁偶极矩与磁偶极子（Eq. 1.121）

半径 $a$、电流 $I$ 的圆环：$M=I\pi a^2=IS$，方向沿环面法向。远区（$R\gg a$）场等同于位于环心的磁偶极子：

$$
\mathbf A_\phi=\frac{M}{4\pi R^2}\sin\theta,\qquad
H_R=\frac{2M\cos\theta}{4\pi R^3},\qquad
H_\theta=\frac{M\sin\theta}{4\pi R^3}. \tag{1.124, 1.125}
$$

### D10. 电位移矢量与位移电流（Eqs. 1.173–1.174）

$$
\mathbf D=\varepsilon\mathbf E,\qquad
\mathbf j_d=\frac{\partial\mathbf D}{\partial t}. \tag{1.173}
$$

### D11. 电荷松弛时间（Eqs. 1.151, 1.167）

$$
\tau_0=\rho_{\rm res}\varepsilon_0=\frac{\varepsilon_0}{\gamma},\qquad
\tau_{0s}=\frac{\varepsilon_0}{\gamma_{\rm av}}=\frac{2\varepsilon_0}{\gamma_1+\gamma_2}. \tag{1.151, 1.167}
$$

### D12. 简谐场的复数振幅、同相分量与正交分量（Eqs. 1.262–1.265, 1.288）

若 $M(t)=M_0\sin(\omega t+\varphi)=\operatorname{Im}(\dot M e^{i\omega t})$，则复振幅
$\dot M=M_0e^{i\varphi}=\operatorname{In}M+i\operatorname{Q}M$，其中

$$
\operatorname{In}M=M_0\cos\varphi,\qquad
\operatorname{Q}M=M_0\sin\varphi,\qquad
|\dot M|=M_0=\sqrt{(\operatorname{In}M)^2+(\operatorname{Q}M)^2}. \tag{1.288}
$$

### D13. 波数与趋肤深度（Eqs. 1.268–1.271）

$$
k^2=i\gamma\mu\omega-\omega^2\varepsilon\mu
\;\xrightarrow{\text{准静态}}\;
k^2=i\gamma\mu\omega, \tag{1.268, 1.269}
$$

$$
k=\frac{1+i}{h},\qquad
h=\left(\frac{2}{\gamma\mu\omega}\right)^{1/2}
=\left(\frac{2\rho_{\rm res}}{\mu\omega}\right)^{1/2}. \tag{1.270, 1.271}
$$

### D14. 两类矢量势：磁型 $\mathbf A^*$ 与电型 $\mathbf A$（Eqs. 1.276, 1.282）

- **磁型矢量势**（用于回线/磁偶极子激励，$\operatorname{div}\mathbf E=0$）：
  $$
  \mathbf E=\operatorname{curl}\mathbf A^*. \tag{1.276}
  $$
- **电型矢量势**（用于接地电极激励，$\operatorname{div}\mathbf H=0$）：
  $$
  \mathbf H=\operatorname{curl}\mathbf A. \tag{1.282}
  $$

### D15. 频率域与时间域响应、阶跃响应与 Duhamel 积分（Eqs. 1.303–1.319）

Fourier 变换对：

$$
F(t)=\frac1{2\pi}\int_{-\infty}^{\infty}F^*(\omega)e^{-i\omega t}\,d\omega,
\qquad
F^*(\omega)=\int_{-\infty}^{\infty}F(t)e^{i\omega t}\,dt. \tag{1.303}
$$

阶跃激励 $H_0(t)=H_0\ (t<0),\ 0\ (t\ge0)$ 下，若 $\mathcal A_i^*(t)$ 为场的单位阶跃响应，则任意激励 $H_0(\tau)$ 的响应为 Duhamel 积分

$$
H_i(t)=\int_0^t\frac{dH_0(\tau)}{d\tau}\,\mathcal A_i^*(t-\tau)\,d\tau. \tag{1.317}
$$

---

## 3. 定理与导出规律（Theorems and Derived Laws）

### 3.1 库仑定律的推论：静电学

#### T1. 面电荷法向电场与立体角（Eqs. 1.10–1.16）

对均匀面电荷 $\sigma=\text{const}$，法向电场

$$
E_n(a)=\frac{\sigma}{4\pi\varepsilon_0}\int_S d\Omega_{aq}
=\frac{\sigma}{4\pi\varepsilon_0}\Omega_a. \tag{1.15, 1.16}
$$

观察点无限接近平面带电面时，$\Omega\to\mp2\pi$，故

$$
E_n(p)=-\frac{\sigma(p)}{2\varepsilon_0}\quad\text{（正面/侧面 2）},\qquad
E_n(p)=+\frac{\sigma(p)}{2\varepsilon_0}\quad\text{（背面/侧面 1）}. \tag{1.19}
$$

#### T2. 法向电场跳跃（Eqs. 1.20–1.23, 1.38）

在任意带电面上，把电场分成面元局部贡献与其余电荷贡献：

$$
E_n^{(2)}(p)-E_n^{(1)}(p)=\frac{\sigma(p)}{\varepsilon_0}. \tag{1.23, 1.38}
$$

这是麦克斯韦第三方程的“面类比”，对任意随时间变化的场都成立（局部面元通量趋于零）。

#### T3. 静电感应：导体内部场为零（Eqs. 1.24–1.28）

静电场中导体内部总场

$$
\mathbf E_i=0, \tag{1.24}
$$

感应面电荷满足

$$
\mathbf E_0(a)+\frac1{4\pi\varepsilon_0}\int_S
\sigma(q)\frac{\mathbf L_{qa}}{L_{qa}^3}\,dS=0
\quad(a\in\text{导体内部}), \tag{1.25, 1.26}
$$

且中性导体总感应电荷为零：

$$
\oint_S \sigma\,dS=0. \tag{1.28}
$$

#### T4. 高斯通量定理（Eqs. 1.30–1.34, 1.39）

单个点电荷 $de$ 在 $q$ 处产生的场，通过任意闭曲面 $S$ 的通量为

$$
\oint_S \mathbf E\cdot d\mathbf S=
\begin{cases}
\dfrac{de}{\varepsilon_0}, & q\text{ 在 }S\text{ 内},\\[4pt]
0, & q\text{ 在 }S\text{ 外}.
\end{cases} \tag{1.31}
$$

对任意电荷分布：

$$
\oint_S \mathbf E\cdot d\mathbf S=\frac1{\varepsilon_0}
\left(\int_V \rho\,dV+\int_S \sigma\,dS+\int_L\lambda\,dl+\sum_i e_i\right)
=\frac{e_V}{\varepsilon_0}. \tag{1.32–1.34}
$$

#### T5. 高斯散度定理与麦克斯韦第三方程（Eqs. 1.35–1.39）

由 $\oint_S\mathbf E\cdot d\mathbf S=\int_V\operatorname{div}\mathbf E\,dV$ 得

$$
\operatorname{div}\mathbf E=\frac{\rho}{\varepsilon_0}, \tag{1.37}
$$

以及界面跳跃形式 (1.38)。三种等价形式：

$$
\oint_S\mathbf E\cdot d\mathbf S=\frac{e}{\varepsilon_0},\qquad
\operatorname{div}\mathbf E=\frac{\rho}{\varepsilon_0},\qquad
E_n^{(2)}-E_n^{(1)}=\frac{\sigma}{\varepsilon_0}. \tag{1.39}
$$

> **适用性**：积分形式处处可用；微分形式要求 $\operatorname{div}\mathbf E$ 存在；在界面处必须用跳跃形式。

#### T6. 静电场是无旋场（Eqs. 1.41–1.50）

单个点电荷的场沿任意路径的电压只与端点有关：

$$
\int_a^b \mathbf E\cdot d\mathbf l
=\frac{de(q)}{4\pi\varepsilon_0}\left(\frac1{L_{qa}}-\frac1{L_{qb}}\right). \tag{1.42, 1.43}
$$

对任意电荷分布，叠加原理给出

$$
\int_{L_1}\mathbf E\cdot d\mathbf l
=\int_{L_2}\mathbf E\cdot d\mathbf l
\quad\Longrightarrow\quad
\oint_L\mathbf E\cdot d\mathbf l=0, \tag{1.44, 1.46}
$$

由斯托克斯定理得

$$
\operatorname{curl}\mathbf E=0, \tag{1.48}
$$

在界面上得切向分量连续：

$$
E_t^{(2)}-E_t^{(1)}=0. \tag{1.49}
$$

三种形式：

$$
\oint_L\mathbf E\cdot d\mathbf l=0,\qquad
\operatorname{curl}\mathbf E=0,\qquad
E_t^{(2)}-E_t^{(1)}=0. \tag{1.50}
$$

> 前两种形式只对静电场（或库仑场分量）成立；切向连续性对时变场仍成立。

#### T7. 电势及其与场强的关系（Eqs. 1.51–1.58）

$$
\mathbf E=-\operatorname{grad}U,\qquad
E_l=-\frac{\partial U}{\partial l}, \tag{1.51, 1.52}
$$

$$
\int_a^b\mathbf E\cdot d\mathbf l=-\int_a^b dU=U(a)-U(b), \tag{1.54}
$$

点电荷与任意分布的势：

$$
U(a)=\frac{de(q)}{4\pi\varepsilon_0 L_{qa}}, \tag{1.57}
$$

$$
U(a)=\frac1{4\pi\varepsilon_0}\left[
\int_V\frac{\rho(q)}{L_{qa}}\,dV+
\int_S\frac{\sigma(q)}{L_{qa}}\,dS+
\int_L\frac{\lambda(q)}{L_{qa}}\,dl+
\sum_i\frac{e_i}{L_{q_i a}}
\right]. \tag{1.58}
$$

#### T8. 泊松方程与拉普拉斯方程（Eqs. 1.59–1.62）

$$
\operatorname{div}\operatorname{grad}U=\nabla^2 U=\Delta U=-\frac{\rho}{\varepsilon_0}; \tag{1.59}
$$

电荷自由区：

$$
\Delta U=\frac{\partial^2U}{\partial x^2}+\frac{\partial^2U}{\partial y^2}
+\frac{\partial^2U}{\partial z^2}=0. \tag{1.61}
$$

体电荷分布的势 (1.62) 是泊松方程的解。泊松/拉普拉斯方程要求二阶空间导数存在，因此不能直接用于面电荷界面。

#### T9. 电势的连续性（Eqs. 1.63–1.64）

穿过任意带电面时，两侧电势连续：

$$
U_1=U_2. \tag{1.64}
$$

这是泊松方程的面类比：面电荷密度有限时，跨越零厚度界面所作的功趋于零。

#### T10. 恒定电流场中的库仑定律与电荷守恒（Eqs. 1.65–1.72）

在只存在库仑场的恒定电流情形 $\mathbf E=\mathbf E^c$，结合欧姆定律 $\mathbf j=\gamma\mathbf E$：

$$
\oint_S\mathbf j\cdot d\mathbf S=0,\qquad
\operatorname{div}\mathbf j=0,\qquad
j_n^{(1)}=j_n^{(2)}. \tag{1.69–1.72}
$$

第二式要求一阶导数存在；界面处用第三式（法向电流连续）。

#### T11. 导电介质中的体电荷与面电荷（Eqs. 1.73–1.79）

由 $\operatorname{div}(\gamma\mathbf E)=0$ 与乘积求导法则：

$$
\gamma\operatorname{div}\mathbf E+\mathbf E\cdot\operatorname{grad}\gamma=0
\quad\Longrightarrow\quad
\rho=-\varepsilon_0\frac{\mathbf E\cdot\operatorname{grad}\gamma}{\gamma}
=-\varepsilon_0\rho_{\rm res}\,\mathbf E\cdot\operatorname{grad}\gamma. \tag{1.74, 1.75}
$$

在两种导电介质界面上，由 $\gamma_1E_n^{(1)}=\gamma_2E_n^{(2)}$ 与
$E_n^{(2)}-E_n^{(1)}=\sigma/\varepsilon_0$ 得

$$
\sigma=2\varepsilon_0\frac{\gamma_1-\gamma_2}{\gamma_1+\gamma_2}E_n^{\rm av},
\qquad E_n^{\rm av}=\frac{E_n^{(1)}+E_n^{(2)}}2. \tag{1.77–1.79}
$$

（若用电阻率表示，见式 (1.141)–(1.143)。）

---

### 3.2 毕奥–萨伐尔定律的推论：恒定磁场

#### T12. 磁矢势与磁场的散度（Eqs. 1.86–1.109）

设 $\mathbf L_{pa}=\mathbf a-\mathbf p$，利用
$\operatorname{grad}_a(1/L_{pa})=-\mathbf L_{pa}/L_{pa}^3$ 与矢量恒等式，可由 (1.83) 得

$$
\mathbf H(a)=\operatorname{curl}_a\mathbf A(a),\qquad
\mathbf A(a)=\frac1{4\pi}\int_V\frac{\mathbf j(p)}{L_{pa}}\,dV
\;\;(+\text{面、线电流项}). \tag{1.92, 1.93}
$$

在电流分布外边界 $S$ 上 $j_n=0$，由 $\operatorname{div}\mathbf j=0$ 与 $S$ 上的积分得

$$
\operatorname{div}\mathbf A=0, \tag{1.101}
$$

且各直角分量满足泊松方程：

$$
\nabla^2\mathbf A=-\mathbf j. \tag{1.104}
$$

于是

$$
\operatorname{div}\mathbf H=\operatorname{div}\operatorname{curl}\mathbf A=0, \tag{1.105, 1.106}
$$

积分形式与界面形式：

$$
\oint_S\mathbf H\cdot d\mathbf S=0,\qquad
H_n^{(1)}=H_n^{(2)}. \tag{1.107, 1.108}
$$

三种形式：

$$
\operatorname{div}\mathbf H=0,\qquad
\oint_S\mathbf H\cdot d\mathbf S=0,\qquad
H_n^{(2)}-H_n^{(1)}=0. \tag{1.109}
$$

#### T13. 安培定律与磁场旋度（Eqs. 1.110–1.114）

由 $\operatorname{curl}\operatorname{curl}\mathbf A
=\operatorname{grad}\operatorname{div}\mathbf A-\nabla^2\mathbf A$ 与
$\operatorname{div}\mathbf A=0,\ \nabla^2\mathbf A=-\mathbf j$ 得

$$
\operatorname{curl}\mathbf H=\mathbf j, \tag{1.110}
$$

积分形式（安培定律）：

$$
\oint_L\mathbf H\cdot d\mathbf l=\int_S\mathbf j\cdot d\mathbf S=I. \tag{1.111}
$$

界面上切向连续；若存在面电流 $\mathbf i$ 则

$$
\mathbf H_t^{(2)}-\mathbf H_t^{(1)}=\mathbf i\times\mathbf n. \tag{1.114}
$$

三种形式：

$$
\operatorname{curl}\mathbf H=\mathbf j,\qquad
\oint_L\mathbf H\cdot d\mathbf l=I,\qquad
H_t^{(2)}-H_t^{(1)}=0\quad(\mathbf i=0). \tag{1.113}
$$

#### T14. 直线电流的磁场（Eqs. 1.115–1.119）

长为有限、观察点距导线 $r$、两端张角 $\alpha_1,\alpha_2$：

$$
H_\phi(a)=\frac{I}{4\pi r}(\sin\alpha_2-\sin\alpha_1). \tag{1.117}
$$

无限长导线：$\alpha_1=-\pi/2,\ \alpha_2=\pi/2$：

$$
H_\phi=\frac{I}{2\pi r}; \tag{1.118}
$$

半无限长导线：

$$
H_\phi=\frac{I}{4\pi r}. \tag{1.119}
$$

#### T15. 圆电流环轴线上的磁场与磁偶极子（Eqs. 1.121–1.130）

半径 $a$、电流 $I$ 的圆环，轴线上距环心 $z$ 处：

$$
H_z=\frac{Ia^2}{2(a^2+z^2)^{3/2}}
=\frac{M}{2\pi(a^2+z^2)^{3/2}},\qquad M=I\pi a^2. \tag{1.121}
$$

远区 $z\gg a$（或 $R\gg a$）退化为磁偶极子场。球坐标 $(R,\theta,\phi)$ 中（偶极矩沿 $z$ 轴）：

$$
A_\phi=\frac{M}{4\pi R^2}\sin\theta, \tag{1.124}
$$

$$
H_R=\frac{2M\cos\theta}{4\pi R^3},\qquad
H_\theta=\frac{M\sin\theta}{4\pi R^3}; \tag{1.125}
$$

轴线上 $H_R=H_z=M/(2\pi z^3),\ H_\theta=0$ (1.126)；赤道面上场与偶极矩反向 (1.127)。柱坐标分量：

$$
H_z=\frac{M}{4\pi R^3}(3\cos^2\theta-1),\qquad
H_r=\frac{3M\sin\theta\cos\theta}{4\pi R^3}. \tag{1.129}
$$

$H_z=0$ 的锥面满足 $\cos^2\theta_0=1/3$，即 $\theta_0\approx54.7^\circ$ 或 $125.3^\circ$ (1.130)。

#### T16. 均匀导电介质中接地电极的磁场（Eqs. 1.132 附近，Fig. 1.32）

- 单个点电极、球对称电流分布：$\mathbf H\equiv0$（对称电流元磁场成对抵消）。
- 两个位于井轴上的电极：磁场仅有 $H_\phi$ 分量，且在轴线上 $H_\phi=0$；由安培定律
  $$
  \pi r^2 j_z=2\pi r H_\phi\quad\Longrightarrow\quad H_\phi=\frac{r j_z}{2}.
  $$

---

### 3.3 电荷守恒与导电介质中的电荷分布

#### T17. 电荷守恒的四种形式（Eqs. 1.131–1.135）

$$
\oint_S\mathbf j\cdot d\mathbf S=-\frac{de}{dt}, \tag{1.131}
$$

$$
\operatorname{div}\mathbf j=-\frac{\partial\rho}{\partial t}, \tag{1.132}
$$

$$
j_n^{(2)}-j_n^{(1)}=-\frac{\partial\sigma}{\partial t}, \tag{1.133}
$$

$$
\sum_i I_i=-\frac{de}{dt}\quad\text{（节点电流定律的时变形式）}. \tag{1.134}
$$

汇总：

$$
\oint_S\mathbf j\cdot d\mathbf S=-\frac{de}{dt},\quad
\operatorname{div}\mathbf j=-\frac{\partial\rho}{\partial t},\quad
j_n^{(2)}-j_n^{(1)}=-\frac{\partial\sigma}{\partial t},\quad
\sum_i I_i=-\frac{de}{dt}. \tag{1.135}
$$

- 第 1 式最普遍，处处成立；
- 第 2 式要求 $\mathbf j$ 连续可微；
- 第 3 式用于带电界面；
- 第 4 式用于集中（线）电流系统，恒定情形即 Kirchhoff 电流定律。

#### T18. 恒定情形（Eqs. 1.136–1.143）

所有时间导数为零：

$$
\oint_S\mathbf j\cdot d\mathbf S=0,\qquad
\operatorname{div}\mathbf j=0,\qquad
\sum I_i=0. \tag{1.136}
$$

结合 $\mathbf j=\gamma\mathbf E$ 与 $\operatorname{div}\mathbf E=\rho/\varepsilon_0$ 得

$$
\rho=-\varepsilon_0\frac{\mathbf E\cdot\operatorname{grad}\gamma}{\gamma}; \tag{1.138}
$$

均匀介质中 $\operatorname{div}\mathbf E=0$ (1.139)。界面上面电荷：

$$
j_n^{(2)}-j_n^{(1)}=0,\qquad E_n^{(2)}-E_n^{(1)}=\frac{\sigma}{\varepsilon_0}, \tag{1.140}
$$

$$
\sigma=2\varepsilon_0\frac{\gamma_1-\gamma_2}{\gamma_1+\gamma_2}E_n^{\rm av}
=2\varepsilon_0\frac{\rho_2-\rho_1}{\rho_1+\rho_2}E_n^{\rm av}. \tag{1.141–1.143}
$$

> 注意正负号：若法向由介质 (1) 指向 (2)，$E_n^{\rm av}=\frac12(E_n^{(1)}+E_n^{(2)})$，
> 则 $\sigma=2\varepsilon_0\frac{\gamma_1-\gamma_2}{\gamma_1+\gamma_2}E_n^{\rm av}$；
> 用电阻率 $\rho_i=1/\gamma_i$ 表示时，
> $\frac{\gamma_1-\gamma_2}{\gamma_1+\gamma_2}=\frac{\rho_2-\rho_1}{\rho_1+\rho_2}$。
> 反射系数型的组合 $\frac{\rho_2-\rho_1}{\rho_1+\rho_2}=\frac{\gamma_1-\gamma_2}{\gamma_1+\gamma_2}$ 总落在 $[-1,1]$ 内，
> 对应原书 $K_{12}$ 的取值范围 (1.146)（具体符号约定请以原书 (1.142) 为准）。

#### T19. 时变场中体电荷的微分方程（Eqs. 1.147–1.158）

由 (1.132)、(1.37) 与 $\mathbf j=\gamma\mathbf E$：

$$
\frac{\partial\rho}{\partial t}+\frac{\rho}{\rho_{\rm res}\varepsilon_0}
=-\mathbf E\cdot\operatorname{grad}\gamma
\qquad\left(\frac1{\rho_{\rm res}\varepsilon_0}=\frac{\gamma}{\varepsilon_0}\right). \tag{1.148}
$$

若 $\mathbf E\cdot\operatorname{grad}\gamma=0$（均匀介质或场垂直于电导率梯度）：

$$
\frac{\partial\rho}{\partial t}+\frac{\rho}{\tau_0}=0
\quad\Longrightarrow\quad
\rho(t)=\rho_0e^{-t/\tau_0},\qquad \tau_0=\rho_{\rm res}\varepsilon_0=\frac{\varepsilon_0}{\gamma}. \tag{1.149–1.151}
$$

一般情形记 $\tau_0=\varepsilon_0/\gamma$、$f(t)=-\mathbf E\cdot\operatorname{grad}\gamma$：

$$
\frac{d\rho}{dt}+\frac{\rho}{\tau_0}=f(t), \tag{1.153}
$$

$$
\rho(t)=\rho_0e^{-t/\tau_0}+e^{-t/\tau_0}\int_0^t e^{s/\tau_0}f(s)\,ds. \tag{1.154}
$$

写回场量：

$$
\rho(t)=\rho_0e^{-t/\tau_0}
-e^{-t/\tau_0}\int_0^t e^{s/\tau_0}\bigl(\mathbf E(s)\cdot\operatorname{grad}\gamma\bigr)\,ds. \tag{1.155, 1.156}
$$

分解为两类电荷：

$$
\rho=\rho_1+\rho_2,\qquad
\rho_1=\rho_0e^{-t/\tau_0},\qquad
\rho_2=-e^{-t/\tau_0}\int_0^t e^{s/\tau_0}\bigl(\mathbf E(s)\cdot\operatorname{grad}\gamma\bigr)\,ds. \tag{1.157, 1.158}
$$

#### T20. 准静态近似下的体电荷（Eqs. 1.159–1.165）

当 $\tau_0$ 远小于观测时间与场变化时间尺度时，对 (1.158) 分部积分并保留首项：

$$
\rho_2(t)\approx-\frac{\varepsilon_0}{\gamma}\,
\mathbf E(t)\cdot\operatorname{grad}\gamma
=-\tau_0\,\mathbf E(t)\cdot\operatorname{grad}\gamma. \tag{1.162}
$$

- **指数变化场** $\mathbf E=\mathbf E_0e^{-t/\tau}\mathbf e_0$（$\tau_0\ll\tau$，$t\gg\tau_0$）：
  $$
  \rho_2(t)=-\tau_0e^{-t/\tau}\mathbf E_0(\mathbf e_0\cdot\operatorname{grad}\gamma). \tag{1.163, 1.164}
  $$
- **正弦变化场** $\mathbf E=\mathbf E_0\sin\omega t\,\mathbf e_0$：精确稳态解为
  $$
  \rho_2(t)=-\frac{\tau_0}{1+\omega^2\tau_0^2}
  \bigl(\sin\omega t-\omega\tau_0\cos\omega t\bigr)
  E_0(\mathbf e_0\cdot\operatorname{grad}\gamma);
  $$
  忽略 $O((\omega\tau_0)^2)$ 项后
  $$
  \rho_2(t)\approx-\tau_0E_0\sin\omega t\,(\mathbf e_0\cdot\operatorname{grad}\gamma)
  =-\tau_0\mathbf E(t)\cdot\operatorname{grad}\gamma. \tag{1.165}
  $$

#### T21. 时变场中的面电荷（Eqs. 1.166–1.172）

结合界面电流跳跃 (1.133) 与 $E_n^{(2)}-E_n^{(1)}=\sigma/\varepsilon_0$ 得

$$
\frac{\partial\sigma}{\partial t}+\frac{\sigma}{\tau_{0s}}
=(\gamma_1-\gamma_2)E_n^{\rm av}(t),\qquad
\tau_{0s}=\frac{2\varepsilon_0}{\gamma_1+\gamma_2}. \tag{1.166, 1.167}
$$

解：

$$
\sigma=\sigma_1+\sigma_2,\qquad
\sigma_1=\sigma_0e^{-t/\tau_{0s}},\qquad
\sigma_2=(\gamma_1-\gamma_2)e^{-t/\tau_{0s}}\int_0^t E_n^{\rm av}(s)e^{s/\tau_{0s}}\,ds. \tag{1.168}
$$

准静态（略去 $\partial\sigma/\partial t$）恢复静态公式：

$$
\sigma_2\approx\tau_{0s}(\gamma_1-\gamma_2)E_n^{\rm av}(t)
=2\varepsilon_0\frac{\gamma_1-\gamma_2}{\gamma_1+\gamma_2}E_n^{\rm av}(t). \tag{1.169}
$$

此时法向电流连续 $j_n^{(1)}=j_n^{(2)}$ (1.172)，但界面仍可带面电荷，只是 $\partial\sigma/\partial t$ 与 $\sigma/\tau_{0s}$ 相比可忽略 (1.170)。

#### T22. 位移电流的引入（Eqs. 1.173–1.177）

由 $\operatorname{div}(\operatorname{curl}\mathbf H)=0$ 与 $\operatorname{curl}\mathbf H=\mathbf j$ 得 $\operatorname{div}\mathbf j=0$，与 $\operatorname{div}\mathbf j=-\partial\rho/\partial t$ 矛盾。令

$$
\operatorname{curl}\mathbf H=\mathbf j+\mathbf X,\qquad
\operatorname{div}\mathbf X=\frac{\partial\rho}{\partial t}
=\frac{\partial}{\partial t}\operatorname{div}\mathbf D
=\operatorname{div}\frac{\partial\mathbf D}{\partial t},
$$

取 $\mathbf X=\partial\mathbf D/\partial t$ 得麦克斯韦第二方程：

$$
\operatorname{curl}\mathbf H=\mathbf j+\frac{\partial\mathbf D}{\partial t},
\qquad
\oint_L\mathbf H\cdot d\mathbf l
=\int_S\left(\mathbf j+\frac{\partial\mathbf D}{\partial t}\right)\cdot d\mathbf S. \tag{1.174, 1.175}
$$

界面切向磁场仍连续（位移电流面密度为零）(1.176)：

$$
\oint_L\mathbf H\cdot d\mathbf l=\int_S\left(\mathbf j+\frac{\partial\mathbf D}{\partial t}\right)\cdot d\mathbf S,\quad
\operatorname{curl}\mathbf H=\mathbf j+\frac{\partial\mathbf D}{\partial t},\quad
H_t^{(2)}-H_t^{(1)}=0. \tag{1.177}
$$

---

### 3.4 法拉第定律与麦克斯韦第一方程

#### T23. 法拉第定律的三种形式（Eqs. 1.178–1.187）

设 $\psi=\int_S\mathbf B\cdot d\mathbf S$，则

$$
\mathcal E=-\frac{d\psi}{dt},\qquad
\oint_L\mathbf E\cdot d\mathbf l=-\frac{d\psi}{dt}
=-\int_S\frac{\partial\mathbf B}{\partial t}\cdot d\mathbf S, \tag{1.178–1.184}
$$

微分形式（斯托克斯定理）：

$$
\operatorname{curl}\mathbf E=-\frac{\partial\mathbf B}{\partial t}. \tag{1.185}
$$

界面条件（切向电场连续）：

$$
\mathbf n\times(\mathbf E_2-\mathbf E_1)=0
\quad\Longleftrightarrow\quad
E_t^{(2)}-E_t^{(1)}=0. \tag{1.186}
$$

汇总：

$$
\oint_L\mathbf E\cdot d\mathbf l=-\int_S\frac{\partial\mathbf B}{\partial t}\cdot d\mathbf S,\qquad
\operatorname{curl}\mathbf E=-\frac{\partial\mathbf B}{\partial t},\qquad
\mathbf n\times(\mathbf E_2-\mathbf E_1)=0. \tag{1.187}
$$

总电场分解（库仑场 + 感应场）：

$$
\mathbf E=\mathbf E^c+\mathbf E^{\rm ind},\qquad
\mathbf E^{\rm ind}=\mathbf E-\mathbf E^c,\qquad
\oint_L\mathbf E^c\cdot d\mathbf l=0. \tag{1.182, 1.183}
$$

#### T24.  solenoid 的涡旋电场（Eqs. 1.188–1.190）

半径 $a$ 的无限长螺线管，内部磁场 $\mathbf B=B_0f(t)\mathbf e_z$，外部为零。由法拉第定律：

- 内部 $r<a$：
  $$
  E_\phi=\frac{\pi r^2}{2\pi r}\frac{dB_0f(t)}{dt}
  =\frac{r}{2}B_0f'(t)\quad\Longrightarrow\quad
  E_\phi=-\frac r2\frac{dB}{dt}\ \text{（含方向约定）}; \tag{1.189}
  $$
- 外部 $r>a$：
  $$
  E_\phi=-\frac{\pi a^2}{2\pi r}B_0f'(t)
  =-\frac{a^2}{2r}B_0f'(t). \tag{1.190}
  $$

要点：在磁场为零的螺线管外部仍存在涡旋电场。

#### T25. 磁偶极子的涡旋电场（Eqs. 1.191–1.205）

磁偶极矩 $M(t)$ 沿 $z$ 轴，忽略位移电流时磁场仍由瞬时值给出：

$$
H_R=\frac{2M(t)\cos\theta}{4\pi R^3},\qquad
H_\theta=\frac{M(t)\sin\theta}{4\pi R^3}. \tag{1.191}
$$

由法拉第定律积分得感应电场仅有 $\phi$ 分量：

$$
E_\phi=-\frac{\mu\sin\theta}{4\pi R^2}\frac{dM(t)}{dt}. \tag{1.196, 1.197}
$$

对正弦激励 $M=M_0\sin\omega t$，$E_\phi$ 与电流/磁场相差 $90^\circ$ (1.199)。

对线性关断磁矩 (1.200)：

$$
M(t)=\begin{cases}M_0,&t\le0,\\ M_0-at,&0\le t\le t_r,\\0,&t\ge t_r,\end{cases}
\qquad a=\frac{M_0}{t_r}, \tag{1.200}
$$

在 $0\le t\le t_r$ 内电场为常量：

$$
E_\phi=\frac{\mu a\sin\theta}{4\pi R^2}. \tag{1.201}
$$

#### T26. 圆电流环的感应电场（Eqs. 1.202–1.205）

由 $\mathbf H=\operatorname{curl}\mathbf A$、$\operatorname{curl}\mathbf E=-\partial\mathbf B/\partial t$ 得

$$
\operatorname{curl}\left(\mathbf E+\frac{\partial\mathbf A}{\partial t}\right)=0
\quad\Longrightarrow\quad
\mathbf E=-\frac{\partial\mathbf A}{\partial t}-\operatorname{grad}U. \tag{1.203}
$$

轴对称时 $\partial U/\partial\phi=0$，故

$$
E_\phi=-\frac{\partial A_\phi}{\partial t}. \tag{1.204}
$$

其中 $A_\phi$ 由椭圆积分 $K(k),E(k)$（模数 $k^2=4ar/((a+r)^2+z^2)$）给出，代入
(1.204) 即得原书 (1.205)；远区 $R\gg a$ 时与磁偶极子场 (1.197) 一致。

#### T27. 细导电环中的感应电流（Eqs. 1.206–1.230）

设薄环电阻 $R$、电感 $L$、外加磁通 $\psi_0(t)$，感应电流 $I(t)$：

$$
\mathbf j_\phi=\gamma(\mathbf E^p+\mathbf E^s), \tag{1.206}
$$

$$
\mathcal E=-\frac{d\psi}{dt},\qquad
\psi=\psi_0+\psi_s,\qquad
\psi_s=LI,\qquad
\mathcal E=RI. \tag{1.207–1.212}
$$

于是

$$
L\frac{dI}{dt}+RI=-\frac{d\psi_0}{dt}
\quad\Longleftrightarrow\quad
\frac{dI}{dt}+\frac{I}{\tau_0}=-\frac1L\frac{d\psi_0}{dt},
\qquad \tau_0=\frac LR. \tag{1.215}
$$

通解：

$$
I(t)=I_0e^{-t/\tau_0}
-\frac1L e^{-t/\tau_0}\int_0^t e^{s/\tau_0}\frac{d\psi_0(s)}{ds}\,ds. \tag{1.216}
$$

**线性斜坡激励** $\psi_0(t)=\psi_0$（$t\le0$），$\psi_0(1-t/t_r)$（$0\le t\le t_r$），$0$（$t\ge t_r$）：

$$
I(t)=\begin{cases}
0,&t\le0,\\[2pt]
\dfrac{\psi_0}{Rt_r}\left(1-e^{-t/\tau_0}\right),&0\le t\le t_r,\\[6pt]
\dfrac{\psi_0}{Rt_r}\left(e^{t_r/\tau_0}-1\right)e^{-t/\tau_0},&t\ge t_r.
\end{cases} \tag{1.220–1.223}
$$

小斜坡时间 $t_r\ll\tau_0$ 时：

$$
I(t)\approx
\begin{cases}
\dfrac{\psi_0}{L}\dfrac{t}{t_r},&0\le t\le t_r,\\[4pt]
\dfrac{\psi_0}{L}e^{-t/\tau_0},&t\ge t_r.
\end{cases} \tag{1.224}
$$

**阶跃激励**（$t_r\to0$）：

$$
I(0^+)=\frac{\psi_0}{L},\qquad
I(t)=\frac{\psi_0}{L}e^{-t/\tau_0}\quad(t>0). \tag{1.225, 1.228, 1.229}
$$

积分关系：

$$
R\int_0^{t_r}I\,dt+LI(t_r)=\psi_0, \tag{1.226, 1.227}
$$

当 $t_r\to0$ 时 $R\int_0^{t_r}I\,dt\to0$，故 $LI(0)=\psi_0$ (1.230)。

**正弦稳态激励** $\psi_0(t)=\psi_0\sin\omega t$：稳态电流

$$
I(t)=a\cos\omega t+b\sin\omega t, \tag{1.235}
$$

$$
a=-\frac{\psi_0\omega R}{R^2+\omega^2L^2},\qquad
b=-\frac{\psi_0\omega^2L}{R^2+\omega^2L^2}. \tag{1.234}
$$

- 同相分量：$\operatorname{In}I=b\sin\omega t$；
- 正交分量：$\operatorname{Q}I=a\cos\omega t$；
- 振幅与相位：
  $$
  A=\sqrt{a^2+b^2}=\frac{\psi_0\omega}{\sqrt{R^2+\omega^2L^2}},\qquad
  \tan\varphi=\frac ab=\frac{R}{\omega L},\qquad
  I=A\sin(\omega t+\varphi). \tag{1.236–1.238}
  $$
- 低频展开（保留主项）：
  $$
  \operatorname{Q}I\approx-\frac{\psi_0\omega}{R}\cos\omega t,\qquad
  \operatorname{In}I\approx-\frac{\psi_0\omega^2L}{R^2}\sin\omega t. \tag{1.239}
  $$

#### T28. 早期/高频渐近行为（Eqs. 1.240–1.245）

对 $n$ 个任意取向的导电环，第 $k$ 个环的电流方程：

$$
R_kI_k+\frac{d}{dt}\left(\psi_{sk}+\psi_{0k}\right)=0,\qquad
\psi_{sk}=\sum_{i}M_{ik}I_i. \tag{1.240, 1.241}
$$

若外磁通在极短时间 $t_r$ 内由 $\psi_{0k}(t_0)$ 阶跃到零，对时间积分并令 $t_r\to0$：

$$
L_kI_k(t_0^+)+\sum_{p\ne k}M_{pk}I_p(t_0^+)=\psi_{0k}(t_0). \tag{1.242}
$$

即：阶跃关断瞬间，所有感应电流在任意环中产生的总磁通恰好等于关断前的原磁通。对连续导电介质：

$$
\mathbf H(t_0^+)=\mathbf H_0,\qquad
\mathbf j(t_0^+)=0,\qquad
\mathbf E(t_0^+)=0\quad(\text{导体内部}). \tag{1.244, 1.245}
$$

这些是瞬变场问题的初始条件，实质上是法拉第定律的另一种表达。高频正弦激励可近似为交替阶跃脉冲，因此高频渐近与早期瞬变渐近一致。

---

### 3.5 电磁场方程组与势函数

#### T29. 麦克斯韦方程组的积分形式（Eqs. 1.246–1.251）

$$
\oint_L\mathbf E\cdot d\mathbf l
=-\int_S\frac{\partial\mathbf B}{\partial t}\cdot d\mathbf S, \tag{1.246}
$$

$$
\oint_L\mathbf H\cdot d\mathbf l
=\int_S\left(\mathbf j+\frac{\partial\mathbf D}{\partial t}\right)\cdot d\mathbf S, \tag{1.247}
$$

$$
\oint_S\mathbf D\cdot d\mathbf S=e, \tag{1.248}
$$

$$
\oint_S\mathbf B\cdot d\mathbf S=0, \tag{1.249}
$$

本构关系：

$$
\mathbf D=\varepsilon\mathbf E,\qquad
\mathbf B=\mu\mathbf H,\qquad
\mathbf j=\gamma\mathbf E.
$$

由 (1.247) 对同一回路 $L$ 的两个曲面 $S_1,S_2$ 相减可导出 (1.248) 与 (1.249)：

$$
\oint_S\mathbf D\cdot d\mathbf S=e,\qquad
\oint_S\mathbf B\cdot d\mathbf S=0. \tag{1.250 附近}
$$

因此也可用等价的四方程形式 (1.251)。

#### T30. 麦克斯韦方程组的微分形式与边界条件（Eqs. 1.252–1.253）

在导数存在点：

$$
\operatorname{curl}\mathbf E=-\frac{\partial\mathbf B}{\partial t},\qquad
\operatorname{curl}\mathbf H=\gamma\mathbf E+\frac{\partial\mathbf D}{\partial t},\qquad
\operatorname{div}\mathbf D=\rho,\qquad
\operatorname{div}\mathbf B=0. \tag{1.252}
$$

界面上：

$$
\mathbf n\times(\mathbf E_2-\mathbf E_1)=0,\qquad
\mathbf n\times(\mathbf H_2-\mathbf H_1)=0. \tag{1.253}
$$

完整定解还需：无穷远条件、源附近行为（趋于一次场）、以及瞬变问题的初始条件。

#### T31. 均匀介质中的波动方程 / 电报方程（Eqs. 1.254–1.256）

在 $\gamma,\mu,\varepsilon$ 空间均匀且无自由体电荷的区域：

$$
\operatorname{curl}\mathbf E=-\mu\frac{\partial\mathbf H}{\partial t},\quad
\operatorname{div}\mathbf E=0,\quad
\operatorname{div}\mathbf H=0,\quad
\operatorname{curl}\mathbf H=\gamma\mathbf E+\varepsilon\frac{\partial\mathbf E}{\partial t}. \tag{1.254}
$$

利用 $\operatorname{curl}\operatorname{curl}\mathbf F
=\operatorname{grad}\operatorname{div}\mathbf F-\nabla^2\mathbf F$ 得

$$
\nabla^2\mathbf E-\gamma\mu\frac{\partial\mathbf E}{\partial t}
-\varepsilon\mu\frac{\partial^2\mathbf E}{\partial t^2}=0, \tag{1.255}
$$

$$
\nabla^2\mathbf H-\gamma\mu\frac{\partial\mathbf H}{\partial t}
-\varepsilon\mu\frac{\partial^2\mathbf H}{\partial t^2}=0. \tag{1.256}
$$

#### T32. 静态、准静态与简谐情形（Eqs. 1.257–1.274）

**静态**（$\partial/\partial t=0$，$\mathbf D=\varepsilon_0\mathbf E,\ \mathbf B=\mu_0\mathbf H$）：

$$
\operatorname{curl}\mathbf E=0,\quad \operatorname{div}\mathbf E=\rho/\varepsilon_0;
\qquad
\operatorname{curl}\mathbf H=\mathbf j,\quad \operatorname{div}\mathbf H=0, \tag{1.257}
$$

界面：

$$
\mathbf n\times(\mathbf E_2-\mathbf E_1)=0,\quad
E_n^{(2)}-E_n^{(1)}=\sigma/\varepsilon_0,\quad
\mathbf n\times(\mathbf H_2-\mathbf H_1)=0,\quad
H_n^{(2)}-H_n^{(1)}=0. \tag{1.258}
$$

**准静态**（略去位移电流）：

$$
\operatorname{curl}\mathbf E=-\mu\frac{\partial\mathbf H}{\partial t},\quad
\operatorname{curl}\mathbf H=\mathbf j,\quad
\operatorname{div}\mathbf E=\frac{\rho}{\varepsilon_0},\quad
\operatorname{div}\mathbf H=0, \tag{1.259}
$$

界面：$\mathbf n\times(\mathbf E_2-\mathbf E_1)=0,\ \mathbf n\times(\mathbf H_2-\mathbf H_1)=0$（面电流为零）(1.260)。扩散方程：

$$
\nabla^2\mathbf E=\gamma\mu\frac{\partial\mathbf E}{\partial t},\qquad
\nabla^2\mathbf H=\gamma\mu\frac{\partial\mathbf H}{\partial t}. \tag{1.261}
$$

**简谐准静态**（时间因子 $e^{i\omega t}$）：

$$
\operatorname{curl}\mathbf E=-i\omega\mu\mathbf H,\quad
\operatorname{div}\mathbf E=\frac{\rho}{\varepsilon_0},\quad
\operatorname{curl}\mathbf H=\gamma\mathbf E,\quad
\operatorname{div}\mathbf H=0, \tag{1.272}
$$

$$
\nabla^2\mathbf H-i\gamma\mu\omega\mathbf H=0,\qquad
\nabla^2\mathbf E-i\gamma\mu\omega\mathbf E=0, \tag{1.273}
$$

其中 $k^2=i\gamma\mu\omega$ (1.269)。在分块均匀介质中，每个均匀块内 $\rho=0$，方程为 (1.274)。

#### T33. 矢量势与规范条件（Eqs. 1.275–1.286）

**磁型矢量势** $\mathbf A^*$（$\operatorname{div}\mathbf E=0$）：

$$
\mathbf E=\operatorname{curl}\mathbf A^*,\qquad
\mathbf H=\gamma\mathbf A^*+\operatorname{grad}\varphi, \tag{1.276, 1.277}
$$

选取规范

$$
\operatorname{div}\mathbf A^*=-i\omega\mu\varphi, \tag{1.279}
$$

则

$$
\nabla^2\mathbf A^*-k^2\mathbf A^*=0,\qquad k^2=i\gamma\mu\omega, \tag{1.280}
$$

$$
\mathbf E=\operatorname{curl}\mathbf A^*,\qquad
\mathbf H=\gamma\mathbf A^*-\frac{1}{i\omega\mu}\operatorname{grad}\operatorname{div}\mathbf A^*. \tag{1.281}
$$

**电型矢量势** $\mathbf A$（$\operatorname{div}\mathbf H=0$）：

$$
\mathbf H=\operatorname{curl}\mathbf A,\qquad
\mathbf E=-i\omega\mu\mathbf A+\operatorname{grad}U, \tag{1.282, 1.283}
$$

选取规范

$$
U=\frac1\gamma\operatorname{div}\mathbf A, \tag{1.284}
$$

则

$$
\nabla^2\mathbf A-k^2\mathbf A=0, \tag{1.285}
$$

$$
\mathbf H=\operatorname{curl}\mathbf A,\qquad
\mathbf E=-i\omega\mu\mathbf A+\frac1\gamma\operatorname{grad}\operatorname{div}\mathbf A. \tag{1.286}
$$

> 注：以上推导采用时间因子 $e^{i\omega t}$；由规范条件可逐一验证 (1.281)、(1.286) 中的符号。
> 这里唯一需要留意的是 $-\frac{1}{i\omega\mu}=\frac{i}{\omega\mu}$，原书 OCR 有时丢失负号。

---

### 3.6 各类电磁响应之间的关系

#### T34. 同相分量与正交分量的关系（Eqs. 1.288–1.299）

设复振幅 $\dot M(\omega)=\operatorname{In}M(\omega)+i\operatorname{Q}M(\omega)$
是频率 $\omega$ 的解析函数（在上半平面解析、无穷远衰减），由柯西积分公式及 Plemelj 公式：

$$
\operatorname{In}M(\omega_0)
=\frac1\pi\operatorname{P}\!\int_{-\infty}^{\infty}
\frac{\operatorname{Q}M(\omega)}{\omega-\omega_0}\,d\omega, \tag{1.298}
$$

$$
\operatorname{Q}M(\omega_0)
=-\frac1\pi\operatorname{P}\!\int_{-\infty}^{\infty}
\frac{\operatorname{In}M(\omega)-\operatorname{In}M(\omega_0)}{\omega-\omega_0}\,d\omega. \tag{1.299}
$$

即实部与虚部互为 Hilbert 变换（Kramers–Kronig 关系）。因此理论上已知一个分量可求另一个分量，但需全频段信息。

#### T35. 振幅响应与相位响应的关系（Eqs. 1.300–1.302）

由 $\ln\dot M=\ln M_0+i\varphi$ 得

$$
\varphi(\omega_0)=-\frac1\pi\int_{-\infty}^{\infty}
\frac{\ln M_0(\omega)-\ln M_0(\omega_0)}{\omega-\omega_0}\,d\omega
\quad\text{（Hilbert 变换形式）}, \tag{1.301}
$$

等价地，在对数频率坐标 $x=\ln\omega$、$L(x)=\ln M_0(e^x)$ 下：

$$
\varphi(\omega_0)=-\frac{1}{\pi}\int_{-\infty}^{\infty}
\frac{dL}{dx}\ln\coth\frac{|x-x_0|}{2}\,dx \quad(\text{符号/常数依约定}). \tag{1.302}
$$

相位由振幅对数频率曲线的斜率在整个频谱上的加权积分决定，权重在 $\omega\approx\omega_0$ 附近对数发散。

#### T36. 频率域与时间域响应：阶跃激励（Eqs. 1.303–1.316）

Fourier 变换对见 (1.303)。阶跃一次场 $H_0(t)=H_0\ (t<0),\ 0\ (t\ge0)$ 的频谱为

$$
H_0(\omega)=\frac{H_0}{i\omega}. \tag{1.305}
$$

由 Fourier 反演并绕开 $\omega=0$ 的极点得瞬变响应：

$$
H(t)=\frac{H_0}{2}+\frac{H_0}{\pi}\int_0^\infty
\frac{\operatorname{Q}H(\omega)\cos\omega t-\operatorname{In}H(\omega)\sin\omega t}{\omega}\,d\omega, \tag{1.312}
$$

以及用正交分量或同相分量表示的等价公式 (1.314)–(1.315)：

$$
H(t)=H_0-\frac{H_0}{\pi}\int_0^\infty
\frac{\operatorname{Q}H(\omega)\sin\omega t}{\omega}\,d\omega
\quad(\text{另一形式}),
$$

$$
\frac{\partial B}{\partial t}(t)=-\frac{H_0}{\pi}\int_0^\infty
\operatorname{Q}B(\omega)\sin\omega t\,d\omega,\qquad
\frac{\partial B}{\partial t}(t)=\frac{H_0}{\pi}\int_0^\infty
\operatorname{In}B(\omega)\cos\omega t\,d\omega. \tag{1.315}
$$

引入相似变量 $y=(\omega/\omega_0)^{1/2}$、$\omega_0=2/(\mu\gamma a^2)$、$t_0=\mu\gamma a^2/2$ 得 (1.316)。

#### T37. Duhamel 积分（Eqs. 1.317–1.320）

任意一次场 $H_0(\tau)$ 可视为一系列阶跃的叠加，单位阶跃响应为 $\mathcal A^*(t-\tau)$ 时：

$$
H_i(t)=\int_0^t\frac{dH_0(\tau)}{d\tau}\,\mathcal A_i^*(t-\tau)\,d\tau. \tag{1.317}
$$

分部积分得第二形式：

$$
H_i(t)=H_0(t)\mathcal A_i^*(0)-H_0(0)\mathcal A_i^*(t)
-\int_0^tH_0(\tau)\frac{\partial\mathcal A_i^*(t-\tau)}{\partial\tau}\,d\tau. \tag{1.318}
$$

对线性斜坡一次场 (1.319)：

$$
H_0(\tau)=\begin{cases}H_0,&\tau\le0,\\ H_0(1-\tau/T),&0\le\tau\le T,\\0,&\tau\ge T,\end{cases} \tag{1.319}
$$

Duhamel 积分化为 (1.320)，当 $T\to0$ 时恢复阶跃响应。

---

## 4. 公式—概念索引（速查）

| 编号 | 内容 | 类别 |
|---|---|---|
| (1.4) | 库仑定律 | 公理 |
| (1.9) | 叠加原理与电场积分表达式 | 公理/定义 |
| (1.13) | 立体角 | 定义 |
| (1.19), (1.23), (1.38) | 面电荷法向场跳跃 | 定理 |
| (1.29)–(1.34) | 电通量与高斯定理 | 定理 |
| (1.37), (1.39) | 微分形式与三种等价形式 | 定理 |
| (1.40)–(1.50) | 电压、路径无关、无旋场 | 定理 |
| (1.51)–(1.58) | 电势与叠加 | 定义/定理 |
| (1.59)–(1.64) | 泊松/拉普拉斯方程、势连续 | 定理 |
| (1.65)–(1.72) | 欧姆定律、恒定电流守恒 | 公理/定理 |
| (1.73)–(1.79), (1.138)–(1.143) | 导电介质中的体/面电荷 | 定理 |
| (1.80)–(1.85) | 毕奥–萨伐尔定律 | 公理 |
| (1.92)–(1.109) | 磁矢势、$\operatorname{div}\mathbf H=0$ | 定理 |
| (1.110)–(1.114) | 安培定律、界面切向条件 | 定理 |
| (1.117)–(1.130) | 直线电流、圆环、磁偶极子 | 例/定理 |
| (1.131)–(1.135) | 电荷守恒四种形式 | 公理 |
| (1.148)–(1.165) | 体电荷松弛与准静态 | 定理 |
| (1.166)–(1.172) | 面电荷松弛与准静态 | 定理 |
| (1.173)–(1.177) | 位移电流与麦克斯韦第二方程 | 公理/定理 |
| (1.178)–(1.187) | 法拉第定律、第一方程 | 公理/定理 |
| (1.188)–(1.205) | 涡旋电场实例 | 例 |
| (1.206)–(1.239) | 细环感应电流与频率响应 | 定理/例 |
| (1.240)–(1.245) | 早期/高频行为与初始条件 | 定理 |
| (1.246)–(1.253) | 麦克斯韦方程组积分/微分形式与边界条件 | 定理 |
| (1.255)–(1.261) | 电报方程、静态/准静态、扩散方程 | 定理 |
| (1.262)–(1.274) | 简谐场、波数、亥姆霍兹方程 | 定义/定理 |
| (1.275)–(1.286) | 磁型/电型矢量势与规范 | 定义/定理 |
| (1.288)–(1.302) | 同相/正交分量、振幅/相位关系 | 定理 |
| (1.303)–(1.320) | Fourier 变换、瞬变响应、Duhamel 积分 | 定义/定理 |

---

*本文稿为 Lean 4 形式化的对照蓝本；各条在 Lean 中的对应声明及形式化程度见
`FORMALIZATION.md`。*
