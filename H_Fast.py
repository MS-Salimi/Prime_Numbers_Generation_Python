def isqrt(x: int) -> int:
    # Exact integer square root via Newton's method (zero float)
    if x < 2:
        return x
    r = 1 << ((x.bit_length() + 1) >> 1)
    while True:
        nr = (r + x // r) >> 1
        if nr >= r:
            return r
        r = nr

def icbrt(x: int) -> int:
    # Exact integer cube root via Newton's method (zero float)
    if x < 2:
        return x
    r = 1 << ((x.bit_length() + 2) // 3)
    while True:
        nr = (2 * r + x // (r * r)) // 3
        if nr >= r:
            return r
        r = nr

def H_Fast(n: int) -> int:
    # 1. Instant lookup for trivial indices
    small = (2, 3, 5, 7, 11)
    if n <= 5:
        return small[n - 1]

    # 2. Fast path for small/medium n: direct cache-resident Wheel-210 segmented sieve
    if n <= 10_000:
        return wheel210_segmented_nth_prime(n)

    # 3. Unconditional integer Rosser-Schoenfeld bracket [L, U] (exact for all n >= 6)
    bn = n.bit_length() - 1
    bbn = bn.bit_length() - 1
    bbn1 = (bn + 1).bit_length() - 1
    L = (693 * n * (bn + bbn - 2)) // 1000 + 1
    U = (694 * n * (bn + bbn1 + 2)) // 1000

    # 4. Sharp pure-integer initial estimate x0 clamped inside [L, U]
    def log_scaled(x: int) -> int:
        bx = x.bit_length() - 1
        p2 = 1 << bx
        return 6931 * bx + (20000 * (x - p2)) // (x + p2)

    ln_n = log_scaled(n)
    ln_ln_n = log_scaled(max(2, ln_n // 10000))
    x0 = (n * (ln_n + ln_ln_n - 10000)) // 10000
    x0 = max(L, min(U, x0))

    # 5. Precompute base primes up to isqrt(U) once (shared by Lehmer/LMO and local sieve)
    base_primes = wheel210_sieve_up_to(isqrt(U))

    # 6. Single exact prime count + unconditional safety loop (guarantees O~(n^(2/3)) even without RH)
    c0 = pi_lehmer_lmo(x0, base_primes)
    delta_cap = max(10_000, (icbrt(n) ** 2) // max(1, bn * bn))

    while abs(n - c0) * (x0.bit_length()) > delta_cap:
        if c0 < n:
            L = x0 + 1
        else:
            U = x0
        if U - L <= delta_cap:
            break
        # Secant-guided integer step clamped safely inside [L, U]
        step = (n - c0) * (log_scaled(x0) // 10000)
        cand = x0 + step
        if cand <= L or cand >= U:
            x0 = (L + U) // 2
        else:
            x0 = cand
        c0 = pi_lehmer_lmo(x0, base_primes)

    # 7. Exact local Wheel-210 segmented sieve with immediate break
    block_size = max(32_768, isqrt(U))

    if c0 < n:
        # Scan upward from x0 + 1
        cnt = c0
        low = x0 + 1
        while True:
            high = min(U, low + block_size - 1)
            for p in wheel210_sieve_segment(low, high, base_primes):
                cnt += 1
                if cnt == n:
                    return p  # Immediate exit on exact n-th prime
            low = high + 1
    else:
        # Scan downward from x0 (handles both c0 == n and c0 > n)
        cnt = c0
        high = x0
        while True:
            low = max(L, high - block_size + 1)
            seg_primes = wheel210_sieve_segment(low, high, base_primes)
            for p in reversed(seg_primes):
                if cnt == n:
                    return p  # Immediate exit on exact n-th prime
                cnt -= 1
            high = low - 1