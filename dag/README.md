# Matching-table inputs

The two cases have 7,003 and 72,040 reachable states. Each state records the active matching, remaining swaps, whether the current odd endpoint has occurred, and whether two initial overlay components have been joined. Geometric certificates encode labeled successor transitions and the flip charge at the matching immediately before the swap. Arithmetic certificates add the child counts and packed weights.

The records in certificates.json.gz contain initial conditions, topologically sorted rows and all labeled edges. The auxiliary shards-128.json.gz file partitions each table into blocks of up to 128 rows. Digits in base 2⁶⁴ encode flip/hive counts in the exponent flip+(r+1)hive. The row counts bound every coefficient by less than the base. The highest flip count is at most r, hence the exponents do not overlap.

Run python3 -IBu dag/certificate.py from the repository root to independently reconstruct all transitions, all counts and the 116 final coefficients. See [the full proof](full-table.md), [the paper definitions](../ORIGINAL-STATEMENT.md) and [the current verification receipt](../verification/kernel-audit.txt).
